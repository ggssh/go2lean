package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Tables that a pure String or Error method can read (issue #915).
//
// A variable of the package that nothing writes has one value for the whole
// run, like a constant, so a method that reads it is as pure as one that reads
// a constant: var names = map[Color]string{Red: "red"}. varWrite tells if a
// variable is one of these. The rule is on each use of the variable in the
// package, and fails closed:
//   - its type has only basic types, arrays, slices, maps and structs of them
//     (plainBoundVar), or it is an error of errors.New (constError);
//   - if a value of the type shares memory when it is copied (a slice, a
//     map), the initial value is a literal, so nothing else has the memory;
//   - each use reads an element, a field or the length, ranges over it, or
//     compares it with nil. A use of the whole value, or of a part of it that
//     shares memory, could give the memory to code that writes it, so it is
//     permitted only for a value with no such memory;
//   - no use assigns to it or to a part of it, takes its address (also for a
//     method with a pointer receiver, or a slice of an array), or gives it to
//     clear or delete;
//   - no other package of the module writes it (externalWrites). An exported
//     variable of another module is not checked, so it is not one of these.

// varWrite gives why v, a variable of the package, can change, or "" if it
// has the value of its declaration for the whole run.
func (t *translator) varWrite(v *types.Var) string {
	if t.varWrites == nil {
		t.varWrites = t.findVarWrites()
	}
	if why := t.varWrites[v]; why != "" {
		return why
	}
	if v.Exported() {
		if t.opts.source {
			return "it is exported, and each package of the program can write it"
		}
		if w, ok := t.externalWrites()[v.Name()]; ok {
			return "another package can write it (" + w.what + ")"
		}
	}
	return ""
}

// findVarWrites gives the variables of the package that its code can write.
func (t *translator) findVarWrites() map[*types.Var]string {
	out := map[*types.Var]string{}
	add := func(v *types.Var, why string) {
		if why != "" && out[v] == "" {
			out[v] = why
		}
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, s := range gd.Specs {
				vs := s.(*ast.ValueSpec)
				for i, id := range vs.Names {
					v, ok := t.info.Defs[id].(*types.Var)
					if !ok {
						continue
					}
					switch {
					case isError(v.Type()):
						if t.varHoldsMemory(v) {
							add(v, "its value is not errors.New with a constant")
						}
					case !plainBoundVar(v.Type()):
						add(v, "its type has a pointer, an interface, a function or a channel")
					case len(vs.Values) == 0 || !holdsMemory(v.Type(), map[types.Type]bool{}):
					case len(vs.Values) != len(vs.Names) || !t.freshLiteral(vs.Values[i]):
						add(v, "its value is not a literal, so other code can have its memory")
					}
				}
			}
		}
		var stack []ast.Node
		ast.Inspect(f, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if id, ok := n.(*ast.Ident); ok {
				if v, ok := t.info.Uses[id].(*types.Var); ok && !v.IsField() && v.Pkg() == t.pkg && v.Parent() == t.pkg.Scope() {
					add(v, t.useWrites(id, stack))
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	return out
}

// freshLiteral tells if each part of the value e that shares memory is a
// composite literal.
func (t *translator) freshLiteral(e ast.Expr) bool {
	e = ast.Unparen(e)
	if isNil(t.info, e) || !holdsMemory(t.info.TypeOf(e), map[types.Type]bool{}) {
		return true
	}
	lit, ok := e.(*ast.CompositeLit)
	if !ok {
		return false
	}
	for _, el := range lit.Elts {
		if kv, ok := el.(*ast.KeyValueExpr); ok {
			// The key of a map or an array has no memory; in a struct literal it
			// is the name of a field.
			el = kv.Value
		}
		if !t.freshLiteral(el) {
			return false
		}
	}
	return true
}

// useWrites gives why the use e of a variable of the package, under the nodes
// of stack, can write it or give its memory to other code, or "".
func (t *translator) useWrites(e ast.Expr, stack []ast.Node) string {
	const writes, gives = "the package writes it", "the package gives its memory to other code"
	copied := func() string {
		if ty := t.info.TypeOf(e); ty == nil || holdsMemory(ty, map[types.Type]bool{}) && !isError(ty) {
			return gives
		}
		return ""
	}
	for i := len(stack) - 1; i >= 0; i-- {
		switch p := stack[i].(type) {
		case *ast.ParenExpr:
			e = p
			continue
		case *ast.SelectorExpr:
			s := t.info.Selections[p]
			if s == nil || p.X != e {
				return gives
			}
			if s.Kind() == types.FieldVal {
				e = p
				continue
			}
			if isError(t.info.TypeOf(e)) {
				return ""
			}
			if _, ptr := s.Obj().Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer); ptr {
				return writes
			}
			return copied()
		case *ast.IndexExpr:
			if p.X == e {
				if b, ok := t.info.TypeOf(e).Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
					return ""
				}
				e = p
				continue
			}
			return copied()
		case *ast.SliceExpr:
			if p.X == e {
				if b, ok := t.info.TypeOf(e).Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
					return ""
				}
				return gives
			}
			return copied()
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				return writes
			}
			return copied()
		case *ast.StarExpr:
			return writes
		case *ast.IncDecStmt:
			return writes
		case *ast.AssignStmt:
			for _, l := range p.Lhs {
				if l == e {
					return writes
				}
			}
			return copied()
		case *ast.RangeStmt:
			if p.Key == e || p.Value == e {
				return writes
			}
			// The value of the loop is a copy of an element.
			switch u := t.info.TypeOf(e).Underlying().(type) {
			case *types.Basic:
				return ""
			case *types.Slice:
				return elemMemory(u.Elem())
			case *types.Array:
				return elemMemory(u.Elem())
			case *types.Map:
				return elemMemory(u.Elem())
			}
			return gives
		case *ast.BinaryExpr:
			if isNil(t.info, p.X) || isNil(t.info, p.Y) {
				return ""
			}
			return copied()
		case *ast.CallExpr:
			if b, ok := t.builtinName(p); ok {
				switch b {
				case "len", "cap":
					return ""
				case "clear", "delete":
					if len(p.Args) > 0 && p.Args[0] == e {
						return writes
					}
				}
			}
			return copied()
		}
		return copied()
	}
	return gives
}

// elemMemory is the answer of useWrites for a copy of an element of type ty.
func elemMemory(ty types.Type) string {
	if holdsMemory(ty, map[types.Type]bool{}) {
		return "the package gives the memory of its elements to other code"
	}
	return ""
}
