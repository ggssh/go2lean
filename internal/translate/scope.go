package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"regexp"
	"strings"
)

// scope tells which declarations of the package the translator must
// translate.
//
// A package with //lean: contracts is translated from those functions: the
// functions that have a //lean: directive, and everything that they use
// (functions, methods, types, variables), are reachable. A construct that
// go2lean cannot translate is an error if it is reachable. If it is not
// reachable, nothing that is verified depends on it, so go2lean leaves it out
// and says nothing. Code that is not reachable but that translates is
// translated, as before, so that it keeps its proof that it does not panic;
// code that uses something that was left out is left out too.
//
// A package with no contracts is strict: every declaration is reachable, so
// each unsupported construct is an error. An imported package with no
// contracts is not (Options.Imported): it has no roots, so what translates
// is translated and the rest is left out, and a use in the importer of what
// is left out is an error there (see depModel).
type scope struct {
	strict  bool
	reach   map[types.Object]bool
	dropped map[types.Object]bool // unreachable declarations that are left out
	// why gives the reason that each declaration is left out, for the
	// error of a package that uses it (see depModel).
	why   map[types.Object]string
	decls []scopeDecl
}

// scopeDecl is a package-level declaration.
type scopeDecl struct {
	obj  types.Object
	node ast.Node
}

// skippable tells if an unsupported construct in the declaration of obj can
// be left out: nothing reachable uses it.
func (s *scope) skippable(obj types.Object) bool {
	return !s.strict && obj != nil && !s.reach[obj]
}

var identRE = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_]*`)

// newScope finds the reachable declarations of the package.
func (t *translator) newScope() *scope {
	s := &scope{reach: map[types.Object]bool{}, dropped: map[types.Object]bool{}, why: map[types.Object]string{}}
	byObj := map[types.Object]ast.Node{}
	methods := map[string][]types.Object{} // method name -> methods of the package
	var roots []types.Object
	var inits []*ast.FuncDecl
	add := func(obj types.Object, node ast.Node) {
		if obj == nil {
			return
		}
		s.decls = append(s.decls, scopeDecl{obj, node})
		byObj[obj] = node
	}
	for _, f := range t.files {
		if t.fset.Position(f.Pos()).Filename == builtinsFile {
			continue
		}
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				obj := t.info.Defs[d.Name]
				add(obj, d)
				if d.Recv != nil {
					methods[d.Name.Name] = append(methods[d.Name.Name], obj)
				}
				if hasDirective(d.Doc) {
					roots = append(roots, obj)
				}
				if d.Recv == nil && d.Name.Name == "init" {
					inits = append(inits, d)
				}
			case *ast.GenDecl:
				for _, sp := range d.Specs {
					switch sp := sp.(type) {
					case *ast.TypeSpec:
						add(t.info.Defs[sp.Name], sp)
					case *ast.ValueSpec:
						for _, n := range sp.Names {
							add(t.info.Defs[n], sp)
						}
					}
				}
			}
		}
	}
	if (len(roots) == 0 && !t.opts.Imported) || t.opts.All {
		s.strict = true
		return s
	}

	var queue []types.Object
	mark := func(obj types.Object) {
		if obj == nil || s.reach[obj] {
			return
		}
		if _, ok := byObj[obj]; !ok {
			return
		}
		s.reach[obj] = true
		queue = append(queue, obj)
	}
	for _, r := range roots {
		mark(r)
	}
	drain := func() {
		for len(queue) > 0 {
			obj := queue[0]
			queue = queue[1:]
			node := byObj[obj]
			// A variable declaration is translated or dropped as a unit. An
			// error on it matters even if only its second name is used (#723).
			if vs, ok := node.(*ast.ValueSpec); ok && len(vs.Names) > 1 {
				for _, id := range vs.Names {
					mark(t.info.Defs[id])
				}
			}
			if fd, ok := node.(*ast.FuncDecl); ok && fd.Doc != nil {
				// A contract can name functions, as in //lean:ensures result == f(x).
				for _, c := range fd.Doc.List {
					if !strings.HasPrefix(c.Text, "//lean:") {
						continue
					}
					for _, name := range identRE.FindAllString(c.Text, -1) {
						mark(t.pkg.Scope().Lookup(name))
						for _, m := range methods[name] {
							mark(m)
						}
					}
				}
			}
			walk := []ast.Node{node}
			fd, isFunc := node.(*ast.FuncDecl)
			jsonTextCalls := isFunc && t.jsonMarshalTextHasBody(fd) && (fd.Recv != nil || fd.Name.Name != "init")
			if isFunc && t.defDirective(fd) != nil {
				// A //lean:def function: go2lean does not translate its Go
				// body, so the body reaches nothing (defs.go).
				walk = []ast.Node{fd.Type}
				if fd.Recv != nil {
					walk = append(walk, fd.Recv)
				}
			}
			for _, w := range walk {
				t.inspectSortCallbacks(w, func(n ast.Node) bool {
					if call, ok := n.(*ast.CallExpr); ok && jsonTextCalls {
						// The encoding/json MarshalText edge has no identifier in Go.
						if method, _ := t.jsonMarshalTextMethod(call); method != nil {
							mark(method)
						}
					}
					id, ok := n.(*ast.Ident)
					if !ok {
						return true
					}
					used := t.info.Uses[id]
					switch u := used.(type) {
					case *types.Func:
						u = u.Origin()
						if u.Pkg() != t.pkg {
							return true
						}
						if sig, ok := u.Type().(*types.Signature); ok && sig.Recv() != nil && types.IsInterface(sig.Recv().Type()) {
							// A call of an interface method can reach each method of that name.
							for _, m := range methods[u.Name()] {
								mark(m)
							}
							return true
						}
						mark(u)
					case *types.Var:
						mark(u.Origin())
					case *types.TypeName:
						mark(u)
						// A value of an error type as an error uses its Error and
						// Unwrap methods (the ErrType instance).
						if t.errTypeOf(u.Type()) != nil {
							for _, m := range []string{"Error", "Unwrap"} {
								if fn := errMethod(u, m); fn != nil {
									mark(fn)
								}
							}
						}
					}
					return true
				})
			}
		}
	}
	// An init function that uses a reachable declaration is reachable: it
	// can write a variable that a reachable function reads (issue #69).
	for {
		drain()
		added := false
		for _, fd := range inits {
			obj := t.info.Defs[fd.Name]
			if s.reach[obj] {
				continue
			}
			uses := false
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					if u := t.info.Uses[id]; u != nil && s.reach[u] {
						uses = true
					}
				}
				return !uses
			})
			if uses {
				mark(obj)
				added = true
			}
		}
		if !added {
			break
		}
	}
	return s
}

// hasDirective tells if a doc comment has a //lean: line. It does not mark
// the comment as read (see translator.directives).
func hasDirective(g *ast.CommentGroup) bool {
	if g == nil {
		return false
	}
	for _, c := range g.List {
		if strings.HasPrefix(c.Text, "//lean:") {
			return true
		}
	}
	return false
}

// objOf gives the object that a package-level declaration declares: for a
// value spec, the first name.
func (t *translator) objOf(n ast.Node) types.Object {
	switch n := n.(type) {
	case *ast.FuncDecl:
		return t.info.Defs[n.Name]
	case *ast.TypeSpec:
		return t.info.Defs[n.Name]
	case *ast.ValueSpec:
		if len(n.Names) > 0 {
			return t.info.Defs[n.Names[0]]
		}
	}
	return nil
}

// report is t.unsupported for a declaration of the package, except that a
// construct that nothing reachable uses is left out without an error: the
// declaration is dropped.
func (t *translator) report(obj types.Object, n ast.Node, what string) {
	if t.scope.skippable(obj) {
		t.drop(obj, t.fset.Position(n.Pos()), "unsupported: "+what)
		return
	}
	t.unsupported(n, what)
}

// drop leaves out a declaration, for the reason why at the position pos.
// The first reason stays.
func (t *translator) drop(obj types.Object, pos token.Position, why string) {
	if obj == nil {
		return
	}
	t.scope.dropped[obj] = true
	if _, ok := t.scope.why[obj]; !ok {
		t.scope.why[obj] = (&Error{Pos: pos, Msg: why}).Error()
	}
}

// dropErr leaves out a declaration for the error e: its first line.
func (t *translator) dropErr(obj types.Object, e *Error) {
	msg, _, _ := strings.Cut(e.Msg, "\n")
	t.drop(obj, e.Pos, msg)
}

// dropFailedUnreachable removes the errors that are in a declaration that
// nothing reachable uses, and drops the declaration. It runs after the
// analyses that come before the translation (the order of the functions, the
// package variables), which report their errors by position.
func (t *translator) dropFailedUnreachable() {
	if t.scope.strict || len(t.errs) == 0 {
		return
	}
	kept := t.errs[:0]
	for _, e := range t.errs {
		if d := t.declAt(e.Pos); d != nil && t.scope.skippable(d.obj) {
			t.dropErr(d.obj, e)
			// A variable spec can declare several names.
			for _, o := range t.scope.decls {
				if o.node == d.node {
					t.dropErr(o.obj, e)
				}
			}
			continue
		}
		kept = append(kept, e)
	}
	t.errs = kept
}

// declAt finds the package-level declaration that contains a position.
func (t *translator) declAt(p token.Position) *scopeDecl {
	for i := range t.scope.decls {
		d := &t.scope.decls[i]
		start, end := t.fset.Position(d.node.Pos()), t.fset.Position(d.node.End())
		if start.Filename == p.Filename && start.Offset <= p.Offset && p.Offset < end.Offset {
			return d
		}
	}
	return nil
}

// usesDropped gives the use of a declaration that was left out in a
// declaration, or nil.
func (t *translator) usesDropped(n ast.Node) *ast.Ident {
	if len(t.scope.dropped) == 0 {
		return nil
	}
	var found *ast.Ident
	t.inspectSortCallbacks(n, func(x ast.Node) bool {
		if found != nil {
			return false
		}
		if id, ok := x.(*ast.Ident); ok {
			obj := t.info.Uses[id]
			if f, ok := obj.(*types.Func); ok {
				obj = f.Origin()
			}
			if obj != nil && t.scope.dropped[obj] {
				found = id
			}
		}
		return true
	})
	return found
}

// attempt runs a translation step for a declaration that can be left out. If
// the step reports errors and nothing reachable uses the declaration, the
// errors are removed and the declaration is dropped: attempt returns false.
// Code that does translate is kept even if nothing reachable uses it, because
// until now go2lean has proved it too (a function with no contract still has
// a proof that it does not panic).
func (t *translator) attempt(obj types.Object, node ast.Node, step func()) bool {
	if t.scope.skippable(obj) {
		if id := t.usesDropped(node); id != nil {
			used := t.info.Uses[id]
			if f, ok := used.(*types.Func); ok {
				used = f.Origin()
			}
			why := "it uses " + id.Name + ", which is left out"
			if w := t.scope.why[used]; w != "" {
				why += " (" + w + ")"
			}
			t.drop(obj, t.fset.Position(id.Pos()), why)
			return false
		}
	}
	before := len(t.errs)
	t.cur = node
	func() {
		defer func() {
			// A bug of go2lean in one declaration must not stop the others.
			if r := recover(); r != nil {
				t.errs = append(t.errs, &Error{Pos: t.fset.Position(node.Pos()), Kind: Internal,
					Msg: fmt.Sprintf("internal error: %v (a bug of go2lean: please open an issue)", r)})
			}
		}()
		step()
	}()
	if len(t.errs) > before && t.scope.skippable(obj) {
		t.dropErr(obj, t.errs[before])
		t.errs = t.errs[:before]
		return false
	}
	return true
}
