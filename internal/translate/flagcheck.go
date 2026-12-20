package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"path/filepath"
)

// Flag registration and flag.Parse (issue #527).
//
// The model of flag.String, flag.Int, flag.Bool, flag.Duration and the Var
// forms gives the value that the flag has after flag.Parse, an opaque
// function of the name, at the call of the registration. Go differs in
// three ways, and the translator rejects each:
//
//  1. A name that is registered twice (or twice by the same call that runs
//     twice) panics in Go ("flag redefined"), and the model does not. So the
//     name is a constant, no other registration in the package has it, and the
//     function that registers runs at most once (main, init, or a function
//     with one call that is not in a loop and whose caller runs at most once).
//  2. flag.Parse changes the registered variables. The model gives one value,
//     so a read before the Parse and a read after it would be equal in the
//     model and not in Go. The variable of a registration is read only after
//     a flag.Parse statement of the same function that follows the
//     registration, and is never written or given away (the pointer of
//     flag.String is not returned, stored or passed; &x of a Var form is a
//     local variable).
//     A package that another package of the program imports (Options.Imported)
//     cannot register at all: its callers, in other packages, can run the
//     function twice or register the same name, and the translator sees one
//     package at a time (issue #602). A method is not known to run once: an
//     interface call or an instance of a generic type is not a use of it.
//  3. flag.Parse exits the program on a bad argument (and on -h). That is the
//     model Std.flagParse in lean/Go2Lean/Sys.lean, not a check here.

// flagRegistration tells whether c is a call of a registration function of
// package flag (not a method) and gives the index of the name argument.
func (t *translator) flagRegistration(c *ast.CallExpr) (name string, nameArg int, ok bool) {
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "flag" || fn.Type().(*types.Signature).Recv() != nil {
		return "", 0, false
	}
	switch fn.Name() {
	case "String", "Int", "Bool", "Duration":
		return fn.Name(), 0, len(c.Args) >= 1
	case "StringVar", "IntVar", "BoolVar", "DurationVar":
		return fn.Name(), 1, len(c.Args) >= 2
	}
	return "", 0, false
}

type flagSite struct {
	call *ast.CallExpr
	name string // the constant name, or "" if it is not a constant
	ok   bool
}

// flagSites gives the registrations of the package, in the order of the
// source, once.
func (t *translator) flagSites() []flagSite {
	if t.flagSiteList != nil {
		return *t.flagSiteList
	}
	out := []flagSite{}
	for _, file := range t.files {
		ast.Inspect(file, func(n ast.Node) bool {
			if fd, ok := n.(*ast.FuncDecl); ok && fd.Doc != nil && docHas(fd.Doc, "//lean:trusted") {
				return false
			}
			c, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			if _, i, ok := t.flagRegistration(c); ok {
				s := flagSite{call: c}
				if v := t.info.Types[c.Args[i]].Value; v != nil && v.Kind() == constant.String {
					s.name, s.ok = constant.StringVal(v), true
				}
				out = append(out, s)
			}
			return true
		})
	}
	t.flagSiteList = &out
	return out
}

// flagUse is a use of a function of the package.
type flagUse struct {
	enclosing *ast.FuncDecl
	call      bool // the use is a call
	repeated  bool // in a loop or a function literal
}

// flagUses gives the uses of the functions of the package, once.
func (t *translator) flagUsesOf(obj types.Object) []flagUse {
	if t.flagUseMap == nil {
		t.flagUseMap = map[types.Object][]flagUse{}
		for _, file := range t.files {
			for _, d := range file.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok || fd.Body == nil {
					continue
				}
				t.collectFlagUses(fd, fd.Body, false)
			}
			// A use outside a function body (a package-level initializer)
			// runs once, but it is not a call of a function that registers
			// that we can follow: count it as repeated.
			for _, d := range file.Decls {
				if gd, ok := d.(*ast.GenDecl); ok {
					t.collectFlagUses(nil, gd, true)
				}
			}
		}
	}
	return t.flagUseMap[obj]
}

func (t *translator) collectFlagUses(fd *ast.FuncDecl, root ast.Node, repeated bool) {
	var walk func(n ast.Node, repeated bool)
	walk = func(n ast.Node, repeated bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			switch m := m.(type) {
			case *ast.ForStmt:
				if m.Init != nil {
					walk(m.Init, repeated)
				}
				for _, x := range []ast.Node{m.Cond, m.Post, m.Body} {
					if x != nil && !isNilNode(x) {
						walk(x, true)
					}
				}
				return false
			case *ast.RangeStmt:
				walk(m.X, repeated)
				walk(m.Body, true)
				return false
			case *ast.FuncLit:
				walk(m.Body, true)
				return false
			case *ast.CallExpr:
				if obj := t.funcObjOf(m.Fun); obj != nil {
					t.flagUseMap[obj] = append(t.flagUseMap[obj], flagUse{enclosing: fd, call: true, repeated: repeated})
					for _, a := range m.Args {
						walk(a, repeated)
					}
					// The callee expression has been recorded: walk only
					// its operands.
					if sel, ok := ast.Unparen(m.Fun).(*ast.SelectorExpr); ok {
						walk(sel.X, repeated)
					}
					return false
				}
			case *ast.Ident:
				if obj, ok := t.info.Uses[m].(*types.Func); ok {
					t.flagUseMap[obj] = append(t.flagUseMap[obj], flagUse{enclosing: fd, repeated: repeated})
				}
			}
			return true
		})
	}
	walk(root, repeated)
}

func isNilNode(n ast.Node) bool {
	switch n := n.(type) {
	case ast.Expr:
		return n == nil
	case ast.Stmt:
		return n == nil
	}
	return false
}

// funcObjOf gives the function or method that the expression names.
func (t *translator) funcObjOf(e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		if fn, ok := t.info.Uses[e].(*types.Func); ok {
			return fn
		}
	case *ast.SelectorExpr:
		if fn, ok := t.info.Uses[e.Sel].(*types.Func); ok {
			return fn
		}
	}
	return nil
}

// flagRunsOnce tells whether the function runs at most once in the program
// as far as the package shows: main of package main and init, and a function
// with at most one use, which is a call outside a loop and a function
// literal, in a function that runs at most once.
func (t *translator) flagRunsOnce(fd *ast.FuncDecl, seen map[*ast.FuncDecl]bool) bool {
	if fd == nil || seen[fd] {
		return false
	}
	seen[fd] = true
	obj := t.info.Defs[fd.Name]
	uses := t.flagUsesOf(obj)
	if fd.Recv == nil && (fd.Name.Name == "init" || (fd.Name.Name == "main" && t.pkg.Name() == "main")) {
		return len(uses) == 0
	}
	if fd.Recv != nil {
		// A method can be called through an interface or as a method of an
		// instance of a generic type, and neither is a use of this
		// declaration, so its uses are not all known (issue #602).
		return false
	}
	switch len(uses) {
	case 0:
		return true // an entry point: the contract assumes a fresh set of flags
	case 1:
		u := uses[0]
		return u.call && !u.repeated && t.flagRunsOnce(u.enclosing, seen)
	}
	return false
}

// checkImportedFlagInits rejects the registrations that run when another
// package imports this one: those in an init function and in the initializer
// of a package variable. They run once for each program that imports the
// package, whatever the importer does, so the importer's own registration of
// the name, or another package's, panics in Go (issue #602). The scope of an
// imported package leaves out an init function that nothing reachable uses,
// so this error is not tied to a declaration: the package has no model.
func (t *translator) checkImportedFlagInits() {
	if !t.opts.Imported {
		return
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && (fd.Recv != nil || fd.Name.Name != "init" || fd.Body == nil) {
				continue
			}
			ast.Inspect(d, func(n ast.Node) bool {
				if fd, ok := n.(*ast.FuncDecl); ok && fd.Doc != nil && docHas(fd.Doc, "//lean:trusted") {
					return false
				}
				if c, ok := n.(*ast.CallExpr); ok {
					if kind, _, ok := t.flagRegistration(c); ok {
						// At the package clause: an error at the call would be
						// dropped with an init function that nothing uses.
						at := t.fset.Position(c.Pos())
						t.unsupportedFix(file.Name, "flag."+kind+" in an init function or a package variable of a package that another package of the program imports",
							fmt.Sprintf("the registration at %s:%d runs in each program that imports the package, so a registration of the same name in another package (or in the importer) panics in Go (flag redefined); the translator sees one package at a time, and the model does not panic", filepath.Base(at.Filename), at.Line),
							"Register the flags in package main (in main, init or a function that main calls once), and give the value to the other packages as an argument (issue #602)")
					}
				}
				return true
			})
		}
	}
}

// checkFlags applies the rules above to the function.
func (f *funcCtx) checkFlags() {
	t := f.t
	if f.fd.Body == nil || f.trusted {
		return
	}
	body := f.fd.Body
	const fix = "Register each flag once, with a constant name, in main, init or a function that main calls once; call flag.Parse() in the same function, after the registrations, before the first use of the flag values; and use the value only by reading it (issue #527)"

	// The registrations of this function.
	type reg struct {
		call  *ast.CallExpr
		obj   types.Object // the variable that the flag is bound to
		start token.Pos
		end   token.Pos
	}
	var regs []reg
	var parses []token.Pos // top-level flag.Parse statements
	for _, s := range body.List {
		if es, ok := s.(*ast.ExprStmt); ok {
			if c, ok := es.X.(*ast.CallExpr); ok && isPkgFunc(t.info, c, "flag", "Parse") {
				parses = append(parses, c.Pos())
			}
		}
	}

	// The declared variables that hold the result of flag.String and the like.
	holder := map[*ast.CallExpr]types.Object{}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			if len(n.Lhs) == 1 && len(n.Rhs) == 1 {
				if c, ok := ast.Unparen(n.Rhs[0]).(*ast.CallExpr); ok {
					if id, ok := n.Lhs[0].(*ast.Ident); ok && id.Name != "_" {
						holder[c] = t.info.ObjectOf(id)
					}
				}
			}
		case *ast.ValueSpec:
			if len(n.Names) == 1 && len(n.Values) == 1 {
				if c, ok := ast.Unparen(n.Values[0]).(*ast.CallExpr); ok && n.Names[0].Name != "_" {
					holder[c] = t.info.ObjectOf(n.Names[0])
				}
			}
		}
		return true
	})

	// Find the registrations with their context (loop, literal).
	var walk func(n ast.Node, repeated bool)
	walk = func(n ast.Node, repeated bool) {
		ast.Inspect(n, func(m ast.Node) bool {
			switch m := m.(type) {
			case *ast.ForStmt:
				if m.Init != nil {
					walk(m.Init, repeated)
				}
				for _, x := range []ast.Node{m.Cond, m.Post} {
					if x != nil && !isNilNode(x) {
						walk(x, true)
					}
				}
				walk(m.Body, true)
				return false
			case *ast.RangeStmt:
				walk(m.X, repeated)
				walk(m.Body, true)
				return false
			case *ast.FuncLit:
				walk(m.Body, true)
				return false
			case *ast.CallExpr:
				kind, i, ok := t.flagRegistration(m)
				if !ok {
					return true
				}
				if repeated {
					t.unsupportedFix(m, "flag."+kind+" in a loop or a function literal",
						"the registration can run twice, and Go panics when a flag name is registered twice (flag redefined); the model does not",
						fix)
					return true
				}
				if v := t.info.Types[m.Args[i]].Value; v == nil || v.Kind() != constant.String {
					t.unsupportedFix(m.Args[i], "a flag name that is not a constant",
						"the translator cannot check that the name is not registered twice, which panics in Go (flag redefined); the model does not",
						fix)
				}
				r := reg{call: m, start: m.Pos(), end: m.End()}
				if i == 0 {
					r.obj = holder[m]
					if r.obj == nil {
						t.unsupportedFix(m, "the result of flag."+kind+" that is not assigned to a variable",
							"flag.Parse changes the value that the pointer points to, and the model gives one value, so the pointer is only read, from a variable of this function after flag.Parse",
							fix)
					}
				} else {
					if u, ok := ast.Unparen(m.Args[0]).(*ast.UnaryExpr); ok && u.Op == token.AND {
						if id, ok := ast.Unparen(u.X).(*ast.Ident); ok {
							if o, ok := t.info.ObjectOf(id).(*types.Var); ok && o.Pos() >= body.Pos() && o.Pos() < body.End() {
								r.obj = o
							}
						}
					}
					if u, isAddr := ast.Unparen(m.Args[0]).(*ast.UnaryExpr); r.obj == nil && isAddr && u.Op == token.AND {
						t.unsupportedFix(m.Args[0], "the variable of flag."+kind+" that is not a local variable of the function",
							"flag.Parse changes the variable, also after the function returns or through a copy of the pointer, and the model does not know that",
							fix)
					}
				}
				regs = append(regs, r)
			}
			return true
		})
	}
	walk(body, false)

	// Names that another registration of the package has.
	sites := t.flagSites()
	for _, r := range regs {
		_, i, _ := t.flagRegistration(r.call)
		v := t.info.Types[r.call.Args[i]].Value
		if v == nil || v.Kind() != constant.String {
			continue
		}
		name := constant.StringVal(v)
		for _, s := range sites {
			if s.call != r.call && s.ok && s.name == name && s.call.Pos() < r.call.Pos() {
				t.unsupportedFix(r.call.Args[i], "the flag name "+quoteGo(name)+", which another registration of the package has",
					"Go panics when a name is registered twice (flag redefined); the model does not",
					fix)
				break
			}
		}
		if t.opts.Imported {
			t.unsupportedFix(r.call, "a flag registration in a package that another package of the program imports",
				"the flags are one set for the whole program: a caller in another package can call "+f.fd.Name.Name+" twice, or register the same name itself or through another package, and Go panics when a name is registered twice (flag redefined); the translator sees one package at a time, and the model does not panic",
				"Register the flags in package main (in main, init or a function that main calls once), and give the value to the other packages as an argument (issue #602)")
		} else if !t.flagRunsOnce(f.fd, map[*ast.FuncDecl]bool{}) {
			t.unsupportedFix(r.call, "a flag registration in a function that can run more than once",
				f.fd.Name.Name+" is called more than once, or in a loop, or as a function value, or by a function that can run more than once; the second registration of the name panics in Go (flag redefined), and the model does not",
				fix)
		}
	}

	// The uses of the variables of the registrations.
	bound := map[types.Object]*reg{}
	for i := range regs {
		if regs[i].obj != nil {
			bound[regs[i].obj] = &regs[i]
		}
	}
	if len(bound) == 0 {
		return
	}
	// license gives the position after which the variable can be read.
	license := func(r *reg) token.Pos {
		for _, p := range parses {
			if p > r.end {
				return p
			}
		}
		return token.NoPos
	}
	{
		var stack []ast.Node
		ast.Inspect(body, func(m ast.Node) bool {
			if m == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			stack = append(stack, m)
			id, ok := m.(*ast.Ident)
			if !ok {
				return true
			}
			obj := t.info.ObjectOf(id)
			r := bound[obj]
			if r == nil {
				return true
			}
			// The declaration or the assignment of the registration.
			if t.info.Defs[id] != nil && id.Pos() < r.start {
				return true
			}
			if t.isRegistrationTarget(stack, r.call) {
				return true
			}
			if _, i, _ := t.flagRegistration(r.call); i == 1 && t.inCall(stack, r.call) {
				return true // &x in the registration
			}
			lic := license(r)
			if lic == token.NoPos || id.Pos() < lic {
				t.unsupportedFix(id, "a use of "+id.Name+", a flag value, before a flag.Parse() statement of the function that follows its registration",
					"flag.Parse changes the value (and can exit), so a value read before it is not the value after it; the model gives one value, so two reads would be equal in the model and not in Go",
					fix)
				return true
			}
			if !flagReadOnly(stack, id, r.call) {
				t.unsupportedFix(id, "a use of the flag value "+id.Name+" that is not a read",
					"a write, a & or a copy of the pointer of a flag lets a later flag.Parse (here or in a function that is called) change the value that the model keeps",
					fix)
			}
			return true
		})
	}
}

func quoteGo(s string) string { return constant.MakeString(s).String() }

// isRegistrationTarget tells whether the identifier at the top of the stack
// is the left-hand side of the assignment or declaration of the call.
func (t *translator) isRegistrationTarget(stack []ast.Node, call *ast.CallExpr) bool {
	if len(stack) < 2 {
		return false
	}
	switch p := stack[len(stack)-2].(type) {
	case *ast.AssignStmt:
		return len(p.Rhs) == 1 && ast.Unparen(p.Rhs[0]) == call
	case *ast.ValueSpec:
		return len(p.Values) == 1 && ast.Unparen(p.Values[0]) == call
	}
	return false
}

func (t *translator) inCall(stack []ast.Node, call *ast.CallExpr) bool {
	for _, n := range stack {
		if n == call {
			return true
		}
	}
	return false
}

// flagReadOnly tells whether the identifier at the top of the stack is read
// as a value: for the pointer of flag.String, only as *p in an expression
// that is not an assignment target, not an operand of &, not the target of
// ++; for a variable of a Var form, only as x.
func flagReadOnly(stack []ast.Node, id *ast.Ident, call *ast.CallExpr) bool {
	n := len(stack)
	isPtr := false
	if c, ok := call.Fun.(*ast.SelectorExpr); ok {
		switch c.Sel.Name {
		case "String", "Int", "Bool", "Duration":
			isPtr = true
		}
	}
	var expr ast.Node = id
	i := n - 2
	if isPtr {
		if i < 0 {
			return false
		}
		st, ok := stack[i].(*ast.StarExpr)
		if !ok {
			return false
		}
		expr = st
		i--
	}
	// Skip parentheses.
	for i >= 0 {
		if p, ok := stack[i].(*ast.ParenExpr); ok {
			expr = p
			i--
			continue
		}
		break
	}
	if i < 0 {
		return true
	}
	switch p := stack[i].(type) {
	case *ast.AssignStmt:
		for _, l := range p.Lhs {
			if l == expr {
				return false
			}
		}
	case *ast.IncDecStmt:
		return false
	case *ast.UnaryExpr:
		if p.Op == token.AND {
			return false
		}
	case *ast.RangeStmt:
		if p.Key == expr || p.Value == expr {
			return false
		}
	}
	return true
}
