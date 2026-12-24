package translate

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"sort"
	"strings"
)

// Function literals that change the variables around them (issue #928).
//
// Lean has no variable that two functions share, so checkClosure rejects a
// function literal that changes a variable of the code around it, or that
// uses one that changes later (a recursive literal is one: it uses its own
// variable). But a literal that the code only calls is a function of the
// package in disguise:
//
//	n := 0                            n := 0
//	add := func(x int) { n += x }     F_add(&n, 1)
//	add(1)                            …
//	                                  func F_add(n *int, x int) { *n += x }
//
// liftClosures makes this rewrite in the Go source, before any analysis, and
// parses and type-checks the result again. The new program does what the old
// one did in Go, and the checks of shared memory and the translation see it
// as if the programmer had written the function: they accept it or reject it
// by the rules that they have for a function with pointer parameters. So the
// only thing that has to be right here is that the two Go programs are the
// same.
//
// They are the same because the name of the literal is bound one time, before
// each call, and is only called: each call runs in the scope of the variable
// that holds the literal, so a captured variable is the same variable at the
// call and in the literal. A captured variable that nothing writes after its
// declaration, and whose address nothing takes, is passed by its value; each
// other one is passed by its address.
//
// A literal that is a value (passed, stored, returned, compared, or the call
// of a defer or a go statement) stays as it is, and checkClosure decides.
// Only literals that checkClosure would reject are lifted, so the code that
// go2lean translates without this keeps its translation.

// liftedLit is a function literal that becomes a function.
type liftedLit struct {
	lit  *ast.FuncLit
	v    *types.Var      // the variable that holds it, or nil for a literal called in place
	bind *ast.AssignStmt // v := lit or v = lit
	decl *ast.DeclStmt   // var v func(…), or nil
	doc  *ast.CommentGroup
	name string // the name of the new function
	// caps are the captured variables, in the order of their declarations.
	caps []*types.Var
	// calls are the calls of the literal.
	calls []*ast.CallExpr
}

// lifter rewrites the literals of one function.
type lifter struct {
	pkg   *types.Package
	info  *types.Info
	fset  *token.FileSet
	file  *ast.File
	src   []byte
	fd    *ast.FuncDecl
	names map[string]bool // the identifiers of the package
	// writes tells if a function of the package can write the memory of its
	// parameter (paramWriters).
	writers map[*types.Func]map[int]bool

	parent map[ast.Node]ast.Node
	lits   []*liftedLit
	byVar  map[*types.Var]*liftedLit
	byLit  map[*ast.FuncLit]*liftedLit
	ptr    map[*types.Var]bool // the variables that go by their address
}

// liftedFunc says where a lifted function comes from.
type liftedFunc struct {
	outer string   // the function that has the literal
	types []string // the types of its parameters and results (sameLifted)
	// ptrs are the names of the captured variables that go by their address:
	// no call passes nil, so that is a part of the contract (contracts).
	ptrs []string
	vals int // the number of the other captured variables
}

// liftResult is a package with lifted functions.
type liftResult struct {
	files []*ast.File            // the files: the old ones where nothing changed
	funcs map[string]*liftedFunc // the lifted functions, by name
	srcs  map[string][]byte      // the new text of the files that changed, by name
	// copied says which parts of the new files are copies of the old ones.
	copied map[*ast.File][]liftSeg
}

// liftClosures rewrites the files of a package. It gives nil if there is
// nothing to lift. The caller type-checks the new files, and
// checks them with sameLifted.
func liftClosures(fset *token.FileSet, pkg *types.Package, info *types.Info, files []*ast.File, srcs map[string][]byte) *liftResult {
	names := map[string]bool{}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				names[id.Name] = true
			}
			return true
		})
	}
	system := systemReach(info, files)
	writers := paramWriters(info, files)
	res := &liftResult{files: slices.Clone(files), funcs: map[string]*liftedFunc{}, srcs: map[string][]byte{}, copied: map[*ast.File][]liftSeg{}}
	for i, file := range files {
		src, ok := srcs[fset.File(file.Pos()).Name()]
		if !ok || bytes.Contains(src, []byte("//line ")) || bytes.Contains(src, []byte("/*line ")) {
			continue // builtinsFile, or a file with lines of its own
		}
		w := &liftText{src: src, tf: fset.File(file.Pos())}
		pos := file.FileStart
		var tail []func()
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || system[info.Defs[fd.Name]] || docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			l := &lifter{pkg: pkg, info: info, fset: fset, file: file, src: src, fd: fd, names: names, writers: writers}
			if !l.plan() {
				continue
			}
			w.copy(pos, fd.Body.Pos())
			l.render(w, fd.Body, nil)
			pos = fd.Body.End()
			for _, c := range l.lits {
				res.funcs[c.name] = l.funcOf(c)
				tail = append(tail, func() { l.function(w, c) })
			}
		}
		if len(tail) == 0 {
			continue
		}
		w.copy(pos, file.FileEnd)
		for _, fn := range tail {
			fn()
		}
		f, err := parser.ParseFile(fset, w.tf.Name(), w.out.String(), parser.ParseComments)
		if err != nil {
			return nil // keep the literals: checkClosure rejects them
		}
		w.mapLines(fset.File(f.Pos()))
		res.files[i], res.srcs[w.tf.Name()] = f, []byte(w.out.String())
		res.copied[f] = w.segs
	}
	if len(res.funcs) == 0 {
		return nil
	}
	return res
}

// sameLifted checks that the new program means what the old one did. The
// parameters of each lifted function have the types that the captured
// variables and the parameters of the literal had, and each name that the
// rewrite copied is still the name of the same thing: a name can mean another
// type, constant or function outside the function.
func (res *liftResult) sameLifted(fset *token.FileSet, pkg *types.Package, info *types.Info, oldPkg *types.Package, oldInfo *types.Info) bool {
	for name, l := range res.funcs {
		fn, ok := pkg.Scope().Lookup(name).(*types.Func)
		if !ok {
			return false
		}
		sig := fn.Type().(*types.Signature)
		if !slices.Equal(tupleTypes(sig.Params(), sig.Results()), l.types) {
			return false
		}
	}
	// An embedded field T is a declaration and a use of one name.
	byPos := func(m map[*ast.Ident]types.Object) map[token.Pos]types.Object {
		out := map[token.Pos]types.Object{}
		for id, o := range m {
			out[id.Pos()] = o
		}
		return out
	}
	defs, uses := byPos(oldInfo.Defs), byPos(oldInfo.Uses)
	for f, segs := range res.copied {
		tf := fset.File(f.Pos())
		// oldPos gives the place in the old file of a part that is a copy.
		oldPos := func(p token.Pos) token.Pos {
			if !p.IsValid() || fset.File(p) != tf {
				return token.NoPos
			}
			off := tf.Offset(p)
			i := sort.Search(len(segs), func(i int) bool { return segs[i].offset > off }) - 1
			if i < 0 || off >= segs[i].offset+segs[i].copied {
				return token.NoPos
			}
			return segs[i].pos + token.Pos(off-segs[i].offset)
		}
		same := true
		ast.Inspect(f, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok || !same {
				return same
			}
			at := oldPos(id.Pos())
			if !at.IsValid() {
				return true
			}
			same = sameObject(info.Defs[id], pkg, defs[at], oldPkg, oldPos) &&
				sameObject(info.Uses[id], pkg, uses[at], oldPkg, oldPos)
			return same
		})
		if !same {
			return false
		}
	}
	return true
}

// sameObject tells if o, in the lifted package pkg, is the object old of the
// package oldPkg.
func sameObject(o types.Object, pkg *types.Package, old types.Object, oldPkg *types.Package, oldPos func(token.Pos) token.Pos) bool {
	if o == nil || old == nil {
		return o == nil && old == nil
	}
	if o.Parent() == types.Universe || old.Parent() == types.Universe {
		return o == old
	}
	if o.Name() != old.Name() || (o.Parent() == pkg.Scope()) != (old.Parent() == oldPkg.Scope()) {
		return false
	}
	if a, ok := o.(*types.PkgName); ok {
		b, ok := old.(*types.PkgName)
		return ok && a.Imported() == b.Imported()
	}
	// A declaration that the rewrite copied is the same declaration. One that
	// it wrote is a parameter of the new function.
	at := oldPos(o.Pos())
	if o.Pkg() == pkg && at.IsValid() && at != old.Pos() {
		return false
	}
	ty, oldTy := types.TypeString(o.Type(), nil), types.TypeString(old.Type(), nil)
	switch o := o.(type) {
	case *types.Var:
		_, ok := old.(*types.Var)
		return ok && (ty == oldTy || !at.IsValid() && ty == "*"+oldTy)
	case *types.Const:
		c, ok := old.(*types.Const)
		return ok && ty == oldTy && constant.Compare(o.Val(), token.EQL, c.Val())
	case *types.TypeName:
		_, ok := old.(*types.TypeName)
		return ok && ty == oldTy
	}
	return ty == oldTy
}

func tupleTypes(ts ...*types.Tuple) []string {
	var out []string
	for _, t := range ts {
		for i := 0; i < t.Len(); i++ {
			out = append(out, types.TypeString(t.At(i).Type(), nil))
		}
	}
	return out
}

// declName names a function declaration: F, or T_M for a method.
func declName(fd *ast.FuncDecl) string {
	if fd.Recv == nil || len(fd.Recv.List) == 0 {
		return fd.Name.Name
	}
	e := fd.Recv.List[0].Type
	for {
		switch x := e.(type) {
		case *ast.StarExpr:
			e = x.X
		case *ast.ParenExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.IndexListExpr:
			e = x.X
		case *ast.Ident:
			return x.Name + "_" + fd.Name.Name
		default:
			return fd.Name.Name
		}
	}
}

// systemReach gives the functions that a //lean:system function can run: the
// state machines have their own rules for captured variables, so these keep
// their literals.
func systemReach(info *types.Info, files []*ast.File) map[types.Object]bool {
	decls := map[types.Object]*ast.FuncDecl{}
	methods := map[string][]types.Object{}
	reach := map[types.Object]bool{}
	var work []types.Object
	add := func(o types.Object) {
		if decls[o] != nil && !reach[o] {
			reach[o] = true
			work = append(work, o)
		}
	}
	var roots []types.Object
	for _, f := range files {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			o := info.Defs[fd.Name]
			decls[o] = fd
			if fd.Recv != nil {
				methods[fd.Name.Name] = append(methods[fd.Name.Name], o)
			}
			if docHas(fd.Doc, "//lean:system") {
				roots = append(roots, o)
			}
		}
	}
	for _, o := range roots {
		add(o)
	}
	for len(work) > 0 {
		o := work[len(work)-1]
		work = work[:len(work)-1]
		ast.Inspect(decls[o].Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				if fn, ok := info.Uses[id].(*types.Func); ok {
					add(fn.Origin())
					if r := fn.Type().(*types.Signature).Recv(); r != nil && types.IsInterface(r.Type()) {
						for _, m := range methods[fn.Name()] {
							add(m)
						}
					}
				}
			}
			return true
		})
	}
	return reach
}

// memRoot gives the variable that a place is in, also through pointers,
// slices and maps.
func memRoot(info *types.Info, e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := info.Uses[x].(*types.Var)
			return v
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.StarExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// directRoot gives the variable whose own memory has the place e: x for x,
// x.f and x[i] of a struct and an array, and nil through a pointer, a slice
// or a map.
func directRoot(info *types.Info, e ast.Expr) *types.Var {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			v, _ := info.Uses[x].(*types.Var)
			return v
		case *ast.SelectorExpr:
			if sel, ok := info.Selections[x]; !ok || sel.Kind() != types.FieldVal {
				return nil
			}
			if _, ok := info.TypeOf(x.X).Underlying().(*types.Pointer); ok {
				return nil
			}
			e = x.X
		case *ast.IndexExpr:
			if _, ok := info.TypeOf(x.X).Underlying().(*types.Array); !ok {
				return nil
			}
			e = x.X
		default:
			return nil
		}
	}
}

// placesWritten calls f for each place that n itself writes: an assignment,
// ++ and --, a range with =, delete, clear and copy.
func placesWritten(info *types.Info, n ast.Node, f func(ast.Expr)) {
	switch n := n.(type) {
	case *ast.AssignStmt:
		for _, l := range n.Lhs {
			if id, ok := l.(*ast.Ident); ok && info.Defs[id] != nil {
				continue
			}
			f(l)
		}
	case *ast.IncDecStmt:
		f(n.X)
	case *ast.RangeStmt:
		if n.Tok == token.ASSIGN {
			for _, e := range []ast.Expr{n.Key, n.Value} {
				if e != nil {
					f(e)
				}
			}
		}
	case *ast.CallExpr:
		if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && len(n.Args) > 0 {
			if b, ok := info.Uses[id].(*types.Builtin); ok && (b.Name() == "delete" || b.Name() == "clear" || b.Name() == "copy") {
				f(n.Args[0])
			}
		}
	}
}

// callArgs gives the declared function of a call and its arguments by the
// index of the parameter, the receiver first.
func callArgs(info *types.Info, c *ast.CallExpr) (*types.Func, []ast.Expr) {
	id := calleeIdent(c)
	if id == nil {
		return nil, nil
	}
	fn, ok := info.Uses[id].(*types.Func)
	if !ok {
		return nil, nil
	}
	args := c.Args
	if fn.Type().(*types.Signature).Recv() != nil {
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return nil, nil
		}
		if s := info.Selections[sel]; s != nil && s.Kind() == types.MethodVal {
			args = append([]ast.Expr{sel.X}, args...)
		}
	}
	return fn.Origin(), args
}

// paramWriters gives the parameters (by index, the receiver first) that the
// functions of the package write through: a hint for which literals
// checkClosure rejects. It does not have to be complete.
func paramWriters(info *types.Info, files []*ast.File) map[*types.Func]map[int]bool {
	out := map[*types.Func]map[int]bool{}
	index := map[*types.Var]int{}
	var decls []*ast.FuncDecl
	for _, f := range files {
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			fn, ok := info.Defs[fd.Name].(*types.Func)
			if !ok {
				continue
			}
			decls = append(decls, fd)
			out[fn] = map[int]bool{}
			for i, p := range allParams(fn.Type().(*types.Signature)) {
				index[p] = i
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range decls {
			fn := info.Defs[fd.Name].(*types.Func)
			mark := func(e ast.Expr) {
				v := memRoot(info, e)
				if i, ok := index[v]; ok && v != nil && !isIdent(e) && !out[fn][i] {
					out[fn][i] = true
					changed = true
				}
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				placesWritten(info, n, mark)
				if c, ok := n.(*ast.CallExpr); ok {
					g, args := callArgs(info, c)
					for i, a := range args {
						if out[g][i] {
							v := memRoot(info, a)
							if k, ok := index[v]; ok && v != nil && !out[fn][k] {
								out[fn][k] = true
								changed = true
							}
						}
					}
				}
				return true
			})
		}
	}
	return out
}

// plan finds the literals of the function to lift, and tells if there is one.
func (l *lifter) plan() bool {
	hasGoto := false
	l.parent = map[ast.Node]ast.Node{}
	var stack []ast.Node
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			l.parent[n] = stack[len(stack)-1]
		}
		stack = append(stack, n)
		if b, ok := n.(*ast.BranchStmt); ok && b.Tok == token.GOTO {
			hasGoto = true // it can pass over the statement that sets the variable
		}
		return true
	})
	if hasGoto {
		return false
	}
	l.candidates()
	for len(l.lits) > 0 {
		l.captures()
		named := l.namedInContracts()
		bad := map[*liftedLit]bool{}
		for _, c := range l.lits {
			if named[c.v] || !l.canLift(c) {
				bad[c] = true
			}
		}
		if len(bad) == 0 {
			break
		}
		l.keep(func(c *liftedLit) bool { return !bad[c] })
		l.dropOrphans()
	}
	l.keepNeeded()
	if len(l.lits) == 0 {
		return false
	}
	l.captures()
	// A literal that stays can leave its contracts to the one around it.
	for _, c := range l.lits {
		if !l.canLift(c) {
			return false
		}
	}
	n := 0
	for _, c := range l.lits {
		base := declName(l.fd) + "_"
		if c.v != nil {
			base += c.v.Name()
		} else {
			n++
			base += fmt.Sprintf("func%d", n)
		}
		c.name = base
		for i := 2; l.names[c.name]; i++ {
			c.name = fmt.Sprintf("%s_%d", base, i)
		}
		l.names[c.name] = true
	}
	return true
}

// keep leaves only the literals that ok accepts.
func (l *lifter) keep(ok func(*liftedLit) bool) {
	var out []*liftedLit
	l.byVar, l.byLit = map[*types.Var]*liftedLit{}, map[*ast.FuncLit]*liftedLit{}
	for _, c := range l.lits {
		if ok(c) {
			out = append(out, c)
			l.byLit[c.lit] = c
			if c.v != nil {
				l.byVar[c.v] = c
			}
		}
	}
	l.lits = out
}

// dropOrphans leaves out the literals whose var statement declares a variable
// that is not lifted, until there is none.
func (l *lifter) dropOrphans() {
	for {
		n, byVar := len(l.lits), l.byVar
		l.keep(func(c *liftedLit) bool {
			if c.decl == nil {
				return true
			}
			for _, id := range c.decl.Decl.(*ast.GenDecl).Specs[0].(*ast.ValueSpec).Names {
				v, _ := l.info.Defs[id].(*types.Var)
				if byVar[v] == nil {
					return false
				}
			}
			return true
		})
		if len(l.lits) == n {
			return
		}
	}
}

// block gives the list of statements that has s, and the index of s.
func (l *lifter) block(s ast.Stmt) ([]ast.Stmt, int) {
	var list []ast.Stmt
	switch p := l.parent[s].(type) {
	case *ast.BlockStmt:
		list = p.List
	case *ast.CaseClause:
		list = p.Body
	case *ast.CommClause:
		if p.Comm != s {
			list = p.Body
		}
	}
	return list, slices.Index(list, s)
}

// candidates finds the literals that the code only calls.
func (l *lifter) candidates() {
	info := l.info
	add := func(c *liftedLit) { l.lits = append(l.lits, c) }
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.CallExpr:
			// func(…) { … }(…)
			if lit, ok := ast.Unparen(n.Fun).(*ast.FuncLit); ok && !l.started(n) {
				add(&liftedLit{lit: lit, calls: []*ast.CallExpr{n}})
			}
		case *ast.AssignStmt:
			if len(n.Lhs) != 1 || len(n.Rhs) != 1 {
				return true
			}
			id, isID := n.Lhs[0].(*ast.Ident)
			lit, isLit := ast.Unparen(n.Rhs[0]).(*ast.FuncLit)
			if !isID || !isLit {
				return true
			}
			list, at := l.block(n)
			if at < 0 {
				return true
			}
			c := &liftedLit{lit: lit, bind: n}
			switch {
			case n.Tok == token.DEFINE:
				c.v, _ = info.Defs[id].(*types.Var)
			case n.Tok == token.ASSIGN:
				// The var statement is before it in the same block.
				c.v, _ = info.Uses[id].(*types.Var)
				for _, s := range list[:at] {
					if d := varDecl(info, s, c.v); d != nil {
						c.decl = d
					}
				}
				if c.decl == nil {
					return true
				}
			}
			if c.v != nil {
				add(c)
			}
		}
		return true
	})
	l.keep(func(*liftedLit) bool { return true })
	// Each other use of the variable is a call after the statement that sets
	// it, or a call in a literal that nothing can call before that.
	bad := map[*types.Var]bool{}
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		v, _ := info.Uses[id].(*types.Var)
		c := l.byVar[v]
		if v == nil || c == nil || c.bind.Lhs[0] == id {
			return true
		}
		var fun ast.Node = id
		for {
			p, ok := l.parent[fun].(*ast.ParenExpr)
			if !ok {
				break
			}
			fun = p
		}
		call, ok := l.parent[fun].(*ast.CallExpr)
		if !ok || call.Fun != fun || l.started(call) {
			bad[v] = true
			return true
		}
		if id.Pos() < c.bind.Pos() && !l.setBeforeCalled(id, c) {
			bad[v] = true
			return true
		}
		c.calls = append(c.calls, call)
		return true
	})
	// Two statements that set one variable are two candidates.
	count := map[*types.Var]int{}
	for _, c := range l.lits {
		if c.v != nil {
			count[c.v]++
		}
	}
	l.keep(func(c *liftedLit) bool { return c.v == nil || !bad[c.v] && count[c.v] == 1 })
	l.dropOrphans()
	for _, c := range l.lits {
		c.doc = l.docOf(c)
	}
}

// started tells if a call is the call of a defer or a go statement: its
// arguments are evaluated before the function runs, and the variables that a
// literal captures are not.
func (l *lifter) started(c *ast.CallExpr) bool {
	switch l.parent[c].(type) {
	case *ast.DeferStmt, *ast.GoStmt:
		return true
	}
	return false
}

// varDecl gives s if it is var v, w func(…): one spec with no values that
// declares v.
func varDecl(info *types.Info, s ast.Stmt, v *types.Var) *ast.DeclStmt {
	d, ok := s.(*ast.DeclStmt)
	if !ok || v == nil {
		return nil
	}
	g, ok := d.Decl.(*ast.GenDecl)
	if !ok || g.Tok != token.VAR || len(g.Specs) != 1 {
		return nil
	}
	spec := g.Specs[0].(*ast.ValueSpec)
	if len(spec.Values) > 0 {
		return nil
	}
	for _, id := range spec.Names {
		if info.Defs[id] == v {
			return d
		}
	}
	return nil
}

// setBeforeCalled tells if the use id of c, which comes before the statement
// that sets c in the text, runs after it: id is in the literal of another
// candidate that is set in the same block, and only such statements and var
// statements with no values are between the two.
func (l *lifter) setBeforeCalled(id *ast.Ident, c *liftedLit) bool {
	list, at := l.block(c.bind)
	for i := at - 1; i >= 0; i-- {
		switch s := list[i].(type) {
		case *ast.AssignStmt:
			other := false
			for _, o := range l.lits {
				if o.bind == s {
					other = true
				}
			}
			if !other {
				return false
			}
			if within(s, id.Pos()) {
				return true
			}
		case *ast.DeclStmt:
			g, ok := s.Decl.(*ast.GenDecl)
			if !ok {
				return false
			}
			for _, spec := range g.Specs {
				if vs, ok := spec.(*ast.ValueSpec); ok && g.Tok == token.VAR && len(vs.Values) > 0 {
					return false
				}
			}
		default:
			return false
		}
	}
	return false
}

// docOf gives the //lean: comment directly before the statement that sets the
// literal, or before its var statement: the contract of the function.
func (l *lifter) docOf(c *liftedLit) *ast.CommentGroup {
	if c.bind == nil {
		return nil
	}
	before := []ast.Node{c.bind}
	if c.decl != nil {
		before = append(before, c.decl)
	}
	for _, n := range before {
		for _, g := range l.file.Comments {
			if hasDirective(g) && within(l.fd.Body, g.Pos()) &&
				l.fset.Position(g.End()).Line == l.fset.Position(n.Pos()).Line-1 {
				return g
			}
		}
	}
	return nil
}

// owns tells if the object is declared in the literal.
func (c *liftedLit) owns(o types.Object) bool { return within(c.lit, o.Pos()) }

// isLocal tells if o is declared in the function, as a parameter, a result
// or a local.
func (l *lifter) isLocal(o types.Object) bool {
	return o.Parent() != nil && o.Parent() != l.pkg.Scope() && o.Parent() != types.Universe && within(l.fd, o.Pos())
}

// captures computes the captured variables of each literal, and the variables
// that go by their address.
func (l *lifter) captures() {
	info := l.info
	sets := map[*liftedLit]map[*types.Var]bool{}
	for _, c := range l.lits {
		set := map[*types.Var]bool{}
		sets[c] = set
		ast.Inspect(c.lit, func(n ast.Node) bool {
			id, ok := n.(*ast.Ident)
			if !ok {
				return true
			}
			v, ok := info.Uses[id].(*types.Var)
			if ok && !v.IsField() && l.isLocal(v) && !c.owns(v) && l.byVar[v] == nil {
				set[v] = true
			}
			return true
		})
		// The contract too can name a variable around the literal.
		for _, d := range l.contractsOf(c) {
			for _, n := range l.contractNames(d, c) {
				if v, ok := n.obj.(*types.Var); ok && l.isLocal(v) && !c.owns(v) && l.byVar[v] == nil {
					set[v] = true
				}
			}
		}
	}
	// A call of a literal passes the variables that it captures.
	for changed := true; changed; {
		changed = false
		for _, c := range l.lits {
			for _, k := range l.lits {
				if !l.callsIn(k, c.lit) {
					continue
				}
				for v := range sets[k] {
					if !c.owns(v) && !sets[c][v] {
						sets[c][v] = true
						changed = true
					}
				}
			}
		}
	}
	written := l.writtenVars()
	l.ptr = map[*types.Var]bool{}
	for _, c := range l.lits {
		c.caps = slices.Collect(maps.Keys(sets[c]))
		sort.Slice(c.caps, func(i, j int) bool { return c.caps[i].Pos() < c.caps[j].Pos() })
		for _, v := range c.caps {
			l.ptr[v] = written[v]
		}
	}
}

// callsIn tells if there is a call of k in n.
func (l *lifter) callsIn(k *liftedLit, n ast.Node) bool {
	return slices.ContainsFunc(k.calls, func(c *ast.CallExpr) bool { return within(n, c.Lparen) })
}

// writtenVars gives the variables that the function writes after their
// declaration, or whose address it takes: also where Go takes it, for a
// method with a pointer receiver and a slice of an array. A return writes the
// named results.
func (l *lifter) writtenVars() map[*types.Var]bool {
	info := l.info
	out := map[*types.Var]bool{}
	mark := func(e ast.Expr) {
		if v := directRoot(info, e); v != nil {
			out[v] = true
		}
	}
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		placesWritten(info, n, mark)
		switch n := n.(type) {
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				mark(n.X)
			}
		case *ast.SliceExpr:
			mark(n.X)
		case *ast.SelectorExpr:
			if sel := info.Selections[n]; sel != nil && sel.Kind() == types.MethodVal {
				if r := sel.Obj().(*types.Func).Type().(*types.Signature).Recv(); r != nil {
					if _, ok := r.Type().Underlying().(*types.Pointer); ok {
						mark(n.X)
					}
				}
			}
		case *ast.FuncLit:
			for i, r := 0, info.TypeOf(n).(*types.Signature).Results(); i < r.Len(); i++ {
				out[r.At(i)] = true
			}
		}
		return true
	})
	if fn, ok := info.Defs[l.fd.Name].(*types.Func); ok {
		for i, r := 0, fn.Type().(*types.Signature).Results(); i < r.Len(); i++ {
			out[r.At(i)] = true
		}
	}
	return out
}

// canLift checks what the new source needs: each captured variable has its
// name at each call, and each type and constant has a text there.
func (l *lifter) canLift(c *liftedLit) bool {
	info := l.info
	for _, call := range c.calls {
		for _, v := range c.caps {
			scope := l.pkg.Scope().Innermost(call.Pos())
			if scope == nil {
				return false
			}
			if _, o := scope.LookupParent(v.Name(), call.Pos()); o != v {
				return false // another variable hides it
			}
		}
		if len(call.Args) == 1 && len(c.caps) > 0 {
			if _, ok := info.TypeOf(call.Args[0]).(*types.Tuple); ok {
				return false // f(g()) where g has several results
			}
		}
	}
	for _, v := range c.caps {
		if v.Name() == "_" || !l.typeOK(v.Type()) {
			return false
		}
		// The parameters of a function and the variables of its body are in
		// one scope: n := n + 1 in the literal is a new variable, and would
		// be an assignment to the parameter n.
		if s := info.Scopes[c.lit.Type]; s == nil || s.Lookup(v.Name()) != nil {
			return false
		}
	}
	if c.doc != nil {
		for _, d := range c.doc.List {
			switch kind, _, ok := cutDirective(d); {
			case !ok:
			case kind != "requires" && kind != "ensures" && kind != "decreases":
				return false // not a contract that the lifted function can have
			}
		}
	}
	ok := true
	ast.Inspect(c.lit, func(n ast.Node) bool {
		id, isID := n.(*ast.Ident)
		if !isID || !ok {
			return ok
		}
		o := info.Uses[id]
		if o == nil || !l.isLocal(o) || c.owns(o) {
			return true
		}
		switch o := o.(type) {
		case *types.TypeName:
			if _, isParam := o.Type().(*types.TypeParam); !isParam {
				ok = false // a type that the function declares
			}
		case *types.Const:
			ok = l.constText(o, id.Pos()) != ""
		}
		return ok
	})
	return ok && l.contractsOK(c) && !(l.usesTypeParams(c) && l.typeParams() == nil)
}

// contractsOf gives the //lean: comments of the literal: its doc comment, and
// those in it that are not of a lifted literal in it.
func (l *lifter) contractsOf(c *liftedLit) []*ast.Comment {
	var out []*ast.Comment
	for _, g := range l.file.Comments {
		if l.contractOwner(g) != c {
			continue
		}
		for _, d := range g.List {
			if _, _, ok := cutDirective(d); ok {
				out = append(out, d)
			}
		}
	}
	return out
}

// contractOwner gives the innermost lifted literal that has the comments, or
// nil for the function itself.
func (l *lifter) contractOwner(g *ast.CommentGroup) *liftedLit {
	var owner *liftedLit
	for _, c := range l.lits {
		if c.doc == g {
			return c
		}
		if within(c.lit, g.Pos()) && (owner == nil || within(owner.lit, c.lit.Pos())) {
			owner = c
		}
	}
	return owner
}

// namedInContracts gives the variables of literals that a contract in the
// function names: the new program has no such variable.
func (l *lifter) namedInContracts() map[*types.Var]bool {
	out := map[*types.Var]bool{}
	for _, g := range l.file.Comments {
		if !within(l.fd.Body, g.Pos()) {
			continue
		}
		owner := l.contractOwner(g)
		for _, d := range g.List {
			for _, n := range l.contractNames(d, owner) {
				if v, ok := n.obj.(*types.Var); ok && l.byVar[v] != nil {
					out[v] = true
				}
			}
		}
	}
	return out
}

// contractsOK tells if each name in the contracts of the literal means the
// same in the lifted function: a name of the code around the literal is a
// captured variable, a constant with a text, or a type parameter that the
// function has too.
func (l *lifter) contractsOK(c *liftedLit) bool {
	res := l.info.TypeOf(c.lit).(*types.Signature).Results()
	for _, d := range l.contractsOf(c) {
		for _, n := range l.contractNames(d, c) {
			if n.obj == nil || !l.isLocal(n.obj) || c.owns(n.obj) {
				continue
			}
			for i := 0; i < res.Len(); i++ {
				// It is not clear if this is the result of the literal, or
				// the variable around it.
				if n.name == "result" && res.Len() == 1 || n.name == fmt.Sprintf("result%d", i) && res.Len() > 1 {
					return false
				}
			}
			switch o := n.obj.(type) {
			case *types.Var:
				if !slices.Contains(c.caps, o) {
					return false
				}
			case *types.Const:
				if l.constText(o, n.at) == "" {
					return false
				}
			case *types.TypeName:
				if _, ok := o.Type().(*types.TypeParam); !ok || !l.usesTypeParams(c) {
					return false
				}
			default:
				return false
			}
		}
	}
	return true
}

// constText gives a Go expression with the value and the type of a local
// constant, for the place at of the function, or "". The package, the file or
// the function can declare a name such as int or true again: then the text
// would mean another thing.
func (l *lifter) constText(c *types.Const, at token.Pos) string {
	b, ok := c.Type().(*types.Basic)
	if !ok {
		return "" // a named type can have another meaning outside
	}
	universe := func(name string) bool {
		scope := l.pkg.Scope().Innermost(at)
		if scope == nil {
			return false
		}
		_, o := scope.LookupParent(name, at)
		return o != nil && o.Parent() == types.Universe
	}
	s := ""
	switch v := c.Val(); v.Kind() {
	case constant.Int:
		s = v.ExactString()
		if b.Kind() == types.UntypedRune {
			r, exact := constant.Int64Val(v)
			if !exact || r < 0 || r > 0x10ffff || r >= 0xd800 && r < 0xe000 {
				return ""
			}
			s = fmt.Sprintf(`'\U%08x'`, r)
		} else if b.Info()&types.IsInteger == 0 {
			return ""
		}
	case constant.String:
		s = v.ExactString()
	case constant.Bool:
		s = v.ExactString()
		if !universe(s) {
			return ""
		}
	default:
		return ""
	}
	if b.Info()&types.IsUntyped != 0 {
		return "(" + s + ")"
	}
	if !universe(b.Name()) {
		return ""
	}
	return b.Name() + "(" + s + ")"
}

// typeOK tells if the type has a text at the end of the file: no type that a
// function declares, and no package that the file does not import.
func (l *lifter) typeOK(ty types.Type) bool {
	ok := true
	types.TypeString(ty, func(p *types.Package) string {
		if p != l.pkg && l.importName(p) == "" {
			ok = false
		}
		return ""
	})
	return ok && !hasLocalType(ty, l.pkg, map[types.Type]bool{})
}

// hasLocalType tells if ty has a type that a function declares in it.
func hasLocalType(ty types.Type, pkg *types.Package, seen map[types.Type]bool) bool {
	if seen[ty] {
		return false
	}
	seen[ty] = true
	rec := func(t types.Type) bool { return hasLocalType(t, pkg, seen) }
	args := func(l *types.TypeList) bool {
		for i := 0; i < l.Len(); i++ {
			if rec(l.At(i)) {
				return true
			}
		}
		return false
	}
	tuple := func(t *types.Tuple) bool {
		for i := 0; i < t.Len(); i++ {
			if rec(t.At(i).Type()) {
				return true
			}
		}
		return false
	}
	switch t := ty.(type) {
	case *types.Named:
		return t.Obj().Pkg() == pkg && t.Obj().Parent() != pkg.Scope() || args(t.TypeArgs())
	case *types.Alias:
		return t.Obj().Pkg() == pkg && t.Obj().Parent() != pkg.Scope() || args(t.TypeArgs())
	case *types.Pointer:
		return rec(t.Elem())
	case *types.Slice:
		return rec(t.Elem())
	case *types.Array:
		return rec(t.Elem())
	case *types.Chan:
		return rec(t.Elem())
	case *types.Map:
		return rec(t.Key()) || rec(t.Elem())
	case *types.Signature:
		return tuple(t.Params()) || tuple(t.Results())
	case *types.Struct:
		for i := 0; i < t.NumFields(); i++ {
			if rec(t.Field(i).Type()) {
				return true
			}
		}
	case *types.Interface:
		// The text of an interface literal can have any type: only the
		// interfaces with no methods and no unions are easy to see.
		return t.NumMethods() > 0 || t.NumEmbeddeds() > 0
	}
	return false
}

// importName gives the name of a package in the file, or "".
func (l *lifter) importName(p *types.Package) string {
	for _, s := range l.file.Imports {
		var o types.Object
		if s.Name != nil {
			o = l.info.Defs[s.Name]
		} else {
			o = l.info.Implicits[s]
		}
		if pn, ok := o.(*types.PkgName); ok && pn.Imported() == p && pn.Name() != "_" && pn.Name() != "." {
			return pn.Name()
		}
	}
	return ""
}

func (l *lifter) typeText(ty types.Type) string {
	return types.TypeString(ty, func(p *types.Package) string {
		if p == l.pkg {
			return ""
		}
		return l.importName(p)
	})
}

// typeParams gives the type parameters of the function, or nil if there are
// none or one has no name or a constraint with no text.
func (l *lifter) typeParams() []*types.TypeParam {
	fn, ok := l.info.Defs[l.fd.Name].(*types.Func)
	if !ok {
		return nil
	}
	sig := fn.Type().(*types.Signature)
	list := sig.TypeParams()
	if sig.RecvTypeParams().Len() > 0 {
		list = sig.RecvTypeParams()
	}
	var out []*types.TypeParam
	for i := 0; i < list.Len(); i++ {
		tp := list.At(i)
		if tp.Obj().Name() == "_" {
			return nil
		}
		types.TypeString(tp.Constraint(), func(p *types.Package) string {
			if p != l.pkg && l.importName(p) == "" {
				out = nil
			}
			return ""
		})
		out = append(out, tp)
	}
	return out
}

// usesTypeParams tells if the literal or a captured variable has a type
// parameter of the function in it.
func (l *lifter) usesTypeParams(c *liftedLit) bool {
	for _, v := range c.caps {
		if mentionsTypeParam(v.Type(), map[types.Type]bool{}) {
			return true
		}
	}
	found := false
	ast.Inspect(c.lit, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if tn, ok := l.info.Uses[id].(*types.TypeName); ok {
				if _, ok := tn.Type().(*types.TypeParam); ok {
					found = true
				}
			}
		}
		return !found
	})
	if found {
		return true
	}
	// A call passes the type parameters on.
	return slices.ContainsFunc(l.lits, func(k *liftedLit) bool {
		return k != c && l.callsIn(k, c.lit) && slices.ContainsFunc(k.caps, func(v *types.Var) bool {
			return mentionsTypeParam(v.Type(), map[types.Type]bool{})
		})
	})
}

func mentionsTypeParam(ty types.Type, seen map[types.Type]bool) bool {
	if seen[ty] {
		return false
	}
	seen[ty] = true
	rec := func(t types.Type) bool { return mentionsTypeParam(t, seen) }
	switch t := types.Unalias(ty).(type) {
	case *types.TypeParam:
		return true
	case *types.Named:
		for i := 0; i < t.TypeArgs().Len(); i++ {
			if rec(t.TypeArgs().At(i)) {
				return true
			}
		}
	case *types.Pointer:
		return rec(t.Elem())
	case *types.Slice:
		return rec(t.Elem())
	case *types.Array:
		return rec(t.Elem())
	case *types.Chan:
		return rec(t.Elem())
	case *types.Map:
		return rec(t.Key()) || rec(t.Elem())
	case *types.Struct:
		for i := 0; i < t.NumFields(); i++ {
			if rec(t.Field(i).Type()) {
				return true
			}
		}
	case *types.Signature:
		for _, tu := range []*types.Tuple{t.Params(), t.Results()} {
			for i := 0; i < tu.Len(); i++ {
				if rec(tu.At(i).Type()) {
					return true
				}
			}
		}
	}
	return false
}

// keepNeeded leaves only the literals that checkClosure would reject, and the
// ones that call them or that they call.
func (l *lifter) keepNeeded() {
	need := map[*liftedLit]bool{}
	for _, c := range l.lits {
		need[c] = l.needed(c)
	}
	for changed := true; changed; {
		changed = false
		for _, c := range l.lits {
			for _, k := range l.lits {
				if need[c] != need[k] && l.callsIn(k, c.lit) {
					need[c], need[k] = true, true
					changed = true
				}
			}
		}
	}
	l.keep(func(c *liftedLit) bool { return need[c] })
	l.dropOrphans()
}

// needed tells if checkClosure rejects the literal: it writes a captured
// variable or memory behind one, a captured variable changes after the
// literal is made, it calls itself, or it has named results.
func (l *lifter) needed(c *liftedLit) bool {
	info := l.info
	if r := info.TypeOf(c.lit).(*types.Signature).Results(); r.Len() > 0 && r.At(0).Name() != "" {
		return true
	}
	if l.callsIn(c, c.lit) {
		return true
	}
	captured := map[*types.Var]bool{}
	for _, v := range c.caps {
		captured[v] = true
	}
	found := false
	mark := func(e ast.Expr) {
		if v := memRoot(info, e); v != nil && captured[v] {
			found = true
		}
	}
	var stack []ast.Node
	ast.Inspect(l.fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		if within(c.lit, n.Pos()) {
			placesWritten(info, n, mark)
			switch n := n.(type) {
			case *ast.UnaryExpr:
				if n.Op == token.AND {
					mark(n.X)
				}
			case *ast.CallExpr:
				fn, args := callArgs(info, n)
				for i, a := range args {
					if l.writers[fn][i] {
						mark(a)
					}
				}
				if fn != nil && fn.Pkg() != l.pkg && fn.Type().(*types.Signature).Recv() != nil && len(args) > 0 {
					// A method of another package with a pointer receiver.
					if _, ok := fn.Type().(*types.Signature).Recv().Type().Underlying().(*types.Pointer); ok {
						if v := directRoot(info, args[0]); v != nil && l.ptr[v] {
							mark(args[0])
						}
					}
				}
			}
			return true
		}
		// A write after the literal in the text, or in a loop around it.
		placesWritten(info, n, func(e ast.Expr) {
			v := memRoot(info, e)
			if v == nil || !captured[v] {
				return
			}
			late := n.Pos() > c.lit.Pos()
			for _, p := range stack {
				switch p.(type) {
				case *ast.ForStmt, *ast.RangeStmt:
					late = late || within(p, c.lit.Pos()) && !within(p, v.Pos())
				}
			}
			found = found || late
		})
		return true
	})
	return found
}

// funcOf describes the new function.
func (l *lifter) funcOf(c *liftedLit) *liftedFunc {
	out := &liftedFunc{outer: declName(l.fd), types: l.sigTypes(c)}
	for _, v := range c.caps {
		if l.ptr[v] {
			out.ptrs = append(out.ptrs, v.Name())
		} else {
			out.vals++
		}
	}
	return out
}

// sigTypes gives the types of the parameters and the results of the new
// function, for sameLifted.
func (l *lifter) sigTypes(c *liftedLit) []string {
	var out []string
	for _, v := range c.caps {
		s := types.TypeString(v.Type(), nil)
		if l.ptr[v] {
			s = types.TypeString(types.NewPointer(v.Type()), nil)
		}
		out = append(out, s)
	}
	sig := l.info.TypeOf(c.lit).(*types.Signature)
	return append(out, tupleTypes(sig.Params(), sig.Results())...)
}

// liftText is the new text of a file, with the place in the old file of each
// part, so that the errors and the comments of loops have their lines.
type liftText struct {
	src  []byte
	tf   *token.File
	out  strings.Builder
	segs []liftSeg
}

type liftSeg struct {
	offset int // in the new text
	pos    token.Pos
	copied int // the length of the part, if it is the text at pos
}

func (w *liftText) copy(from, to token.Pos) {
	if s := string(w.src[w.tf.Offset(from):w.tf.Offset(to)]); s != "" {
		w.write(s, from)
		w.segs[len(w.segs)-1].copied = len(s)
	}
}

// write adds text that stands for the place at in the old file.
func (w *liftText) write(s string, at token.Pos) {
	if s != "" {
		w.segs = append(w.segs, liftSeg{offset: w.out.Len(), pos: at})
		w.out.WriteString(s)
	}
}

// blank adds the line breaks of a part that is left out.
func (w *liftText) blank(from, to token.Pos) {
	w.write(strings.Repeat("\n", strings.Count(string(w.src[w.tf.Offset(from):w.tf.Offset(to)]), "\n")), from)
}

// mapLines gives the new file the lines and columns of the old one.
func (w *liftText) mapLines(tf *token.File) {
	for _, s := range w.segs {
		if s.offset >= tf.Size() {
			continue
		}
		p := w.tf.Position(s.pos)
		tf.AddLineColumnInfo(s.offset, p.Filename, p.Line, p.Column)
	}
}

// liftEdit replaces the text from from to to. put writes the new text.
type liftEdit struct {
	from, to token.Pos
	put      func()
}

// render writes the text of n in the function of cur (nil: the function
// itself) with its edits.
func (l *lifter) render(w *liftText, n ast.Node, cur *liftedLit) {
	var edits []liftEdit
	info := l.info
	replace := func(from, to token.Pos, text string) {
		edits = append(edits, liftEdit{from, to, func() { w.write(text, from) }})
	}
	blank := func(from, to token.Pos) {
		edits = append(edits, liftEdit{from, to, func() { w.blank(from, to) }})
	}
	ast.Inspect(n, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return l.byLit[n] == nil || n == lit(cur)
		case *ast.AssignStmt:
			for _, c := range l.lits {
				if c.bind == n {
					blank(n.Pos(), n.End())
					if c.doc != nil {
						blank(c.doc.Pos(), c.doc.End())
					}
					return false
				}
			}
		case *ast.DeclStmt:
			for _, c := range l.lits {
				if c.decl == n {
					blank(n.Pos(), n.End())
					return false
				}
			}
		case *ast.CallExpr:
			c := l.called(n)
			if c == nil {
				return true
			}
			replace(n.Fun.Pos(), n.Fun.End(), c.name+l.instance(c))
			var caps []string
			for _, v := range c.caps {
				if l.ptr[v] && (cur == nil || cur.owns(v)) {
					caps = append(caps, "&"+v.Name())
				} else {
					caps = append(caps, v.Name())
				}
			}
			if len(caps) > 0 {
				s := strings.Join(caps, ", ")
				if len(n.Args) > 0 {
					s += ", "
				}
				replace(n.Lparen+1, n.Lparen+1, s)
			}
		case *ast.UnaryExpr:
			if id, ok := ast.Unparen(n.X).(*ast.Ident); ok && n.Op == token.AND && l.pointer(id, cur) {
				replace(n.Pos(), n.End(), id.Name)
				return false
			}
		case *ast.SelectorExpr:
			if id, ok := n.X.(*ast.Ident); ok && l.pointer(id, cur) {
				if _, ok := info.TypeOf(id).Underlying().(*types.Struct); ok {
					return false // x.f goes through the pointer
				}
			}
		case *ast.Ident:
			if cur == nil {
				return true
			}
			if l.pointer(n, cur) {
				if l.whole(n) {
					replace(n.Pos(), n.End(), "*"+n.Name)
				} else {
					replace(n.Pos(), n.End(), "(*"+n.Name+")")
				}
			} else if c, ok := info.Uses[n].(*types.Const); ok && l.isLocal(c) && !cur.owns(c) {
				replace(n.Pos(), n.End(), l.constText(c, n.Pos()))
			}
		}
		return true
	})
	if cur != nil {
		for _, g := range l.file.Comments {
			if within(n, g.Pos()) {
				for _, c := range g.List {
					if s := l.contract(c, cur); s != c.Text {
						replace(c.Pos(), c.End(), s)
					}
				}
			}
		}
	}
	sort.SliceStable(edits, func(i, j int) bool { return edits[i].from < edits[j].from })
	pos := n.Pos()
	for _, e := range edits {
		if e.from < pos {
			continue // in a part that is left out
		}
		w.copy(pos, e.from)
		e.put()
		pos = e.to
	}
	w.copy(pos, n.End())
}

// whole tells if id is all of an operand of a statement or an argument of a
// call, where *id needs no parentheses: the checks of the shared memory know
// *s = append(*s, x).
func (l *lifter) whole(id *ast.Ident) bool {
	switch p := l.parent[id].(type) {
	case *ast.AssignStmt, *ast.IncDecStmt, *ast.ReturnStmt, *ast.RangeStmt, *ast.KeyValueExpr:
		return true
	case *ast.CallExpr:
		return p.Fun != id
	}
	return false
}

func lit(c *liftedLit) *ast.FuncLit {
	if c == nil {
		return nil
	}
	return c.lit
}

// called gives the lifted literal that a call calls, or nil.
func (l *lifter) called(n *ast.CallExpr) *liftedLit {
	for _, c := range l.lits {
		if slices.Contains(c.calls, n) {
			return c
		}
	}
	return nil
}

// pointer tells if id is a variable that the function of cur has the address
// of.
func (l *lifter) pointer(id *ast.Ident, cur *liftedLit) bool {
	v, ok := l.info.Uses[id].(*types.Var)
	return ok && cur != nil && l.ptr[v] && !cur.owns(v) && slices.Contains(cur.caps, v)
}

// contract rewrites a //lean: comment in the function of cur: a captured
// variable that goes by its address is *x there, and a constant is its value.
func (l *lifter) contract(c *ast.Comment, cur *liftedLit) string {
	var out strings.Builder
	last := 0
	for _, n := range l.contractNames(c, cur) {
		text := ""
		switch o := n.obj.(type) {
		case *types.Var:
			if l.ptr[o] && !cur.owns(o) && slices.Contains(cur.caps, o) {
				text = "(*" + n.name + ")"
			}
		case *types.Const:
			if l.isLocal(o) && !cur.owns(o) {
				text = l.constText(o, n.at)
			}
		}
		if text != "" {
			out.WriteString(c.Text[last:n.offset] + text)
			last = n.offset + len(n.name)
		}
	}
	return out.String() + c.Text[last:]
}

// contractName is a name in a //lean: comment.
type contractName struct {
	name   string
	offset int          // in the text of the comment
	at     token.Pos    // the place in the code whose names the comment uses
	obj    types.Object // or nil if the code has no such name
}

// contractNames gives the names in a //lean: comment of cur (nil: of the
// function itself), but not the fields and methods (x.f), the variables of the
// quantifiers, and the functions that only contracts have (old).
func (l *lifter) contractNames(c *ast.Comment, cur *liftedLit) []contractName {
	kind, _, ok := cutDirective(c)
	if !ok {
		return nil
	}
	head := len("//lean:") + len(kind)
	body := c.Text[head:]
	// The scope of the comment: that of the statement after it. The doc
	// comment is outside the literal, so its names are those of the scope
	// where the literal is made, except its parameters.
	at := c.Pos()
	code := l.fd.Body
	if cur != nil {
		code = cur.lit.Body
		if !within(cur.lit, at) {
			at = code.Lbrace + 1
		}
	}
	ast.Inspect(code, func(n ast.Node) bool {
		// The contract of a loop can name the variables of the loop.
		var body *ast.BlockStmt
		switch n := n.(type) {
		case *ast.ForStmt:
			body = n.Body
		case *ast.RangeStmt:
			body = n.Body
		default:
			return true
		}
		if n.Pos() > c.End() && l.onlyComments(c.End(), n.Pos()) {
			at = body.Lbrace + 1
		}
		return true
	})
	scope := l.pkg.Scope().Innermost(at)
	if scope == nil {
		return nil
	}
	type word struct {
		offset int
		tok    token.Token
		lit    string
	}
	var toks []word
	var s scanner.Scanner
	fset := token.NewFileSet()
	s.Init(fset.AddFile("", -1, len(body)), []byte(body), func(token.Position, string) {}, 0)
	for {
		pos, tok, lit := s.Scan()
		if tok == token.EOF {
			break
		}
		toks = append(toks, word{int(pos) - 1, tok, lit})
	}
	// A quantifier extends to the end of the group that has it.
	type quantifier struct {
		depth int
		names map[string]bool
	}
	var bound []quantifier
	var out []contractName
	depth := 0
	next := func(i int) token.Token {
		if i+1 < len(toks) {
			return toks[i+1].tok
		}
		return token.EOF
	}
	for i := 0; i < len(toks); i++ {
		k := toks[i]
		switch k.tok {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			depth++
		case token.RPAREN, token.RBRACK, token.RBRACE:
			depth--
			for len(bound) > 0 && bound[len(bound)-1].depth > depth {
				bound = bound[:len(bound)-1]
			}
		}
		if k.tok != token.IDENT || i > 0 && toks[i-1].tok == token.PERIOD {
			continue
		}
		if _, ok := quantifierAt(body, k.offset); ok {
			q := quantifier{depth, map[string]bool{}}
			first := i
			for i++; i < len(toks) && toks[i].tok != token.COLON; i++ {
				// i, j int: the type is not a variable.
				if toks[i].tok == token.IDENT && (i-1 == first || toks[i-1].tok != token.IDENT) {
					q.names[toks[i].lit] = true
				}
			}
			bound = append(bound, q)
			continue
		}
		if slices.ContainsFunc(bound, func(q quantifier) bool { return q.names[k.lit] }) ||
			next(i) == token.LPAREN && slices.Contains(contractFuncs, k.lit) {
			continue
		}
		_, o := scope.LookupParent(k.lit, at)
		out = append(out, contractName{k.lit, head + k.offset, at, o})
	}
	return out
}

// onlyComments tells if only comments are between two places of the file.
func (l *lifter) onlyComments(from, to token.Pos) bool {
	tf := l.fset.File(l.file.Pos())
	text := string(l.src[tf.Offset(from):tf.Offset(to)])
	for _, line := range strings.Split(text, "\n") {
		if line = strings.TrimSpace(line); line != "" && !strings.HasPrefix(line, "//") {
			return false
		}
	}
	return true
}

// instance gives the type arguments of a call of the lifted function.
func (l *lifter) instance(c *liftedLit) string {
	if !l.usesTypeParams(c) {
		return ""
	}
	var names []string
	for _, tp := range l.typeParams() {
		names = append(names, tp.Obj().Name())
	}
	return "[" + strings.Join(names, ", ") + "]"
}

// function writes the declaration of the lifted function.
func (l *lifter) function(w *liftText, c *liftedLit) {
	at := c.lit.Pos()
	w.write("\n\n", at)
	if c.doc != nil {
		for _, d := range c.doc.List {
			w.write(l.contract(d, c)+"\n", d.Pos())
		}
	}
	w.write("func "+c.name, at)
	if l.usesTypeParams(c) {
		var ps []string
		for _, tp := range l.typeParams() {
			ps = append(ps, tp.Obj().Name()+" "+l.typeText(tp.Constraint()))
		}
		w.write("["+strings.Join(ps, ", ")+"]", at)
	}
	w.write("(", at)
	for _, v := range c.caps {
		star := ""
		if l.ptr[v] {
			star = "*"
		}
		w.write(v.Name()+" "+star+l.typeText(v.Type())+", ", at)
	}
	for _, f := range c.lit.Type.Params.List {
		if len(f.Names) == 0 {
			w.write("_ ", at)
		}
		l.render(w, f, c)
		w.write(", ", at)
	}
	w.write(") ", at)
	if c.lit.Type.Results != nil {
		l.render(w, c.lit.Type.Results, c)
		w.write(" ", at)
	}
	l.render(w, c.lit.Body, c)
	w.write("\n", c.lit.End())
}
