package translate

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

// Package-level variables that another package of the module writes
// (issue #721).
//
// pkgVars takes a package-level variable that no function of the package
// changes as a constant of the model. Another package can write an exported
// variable by its name (a.Limit = 20, in an init function, a function that
// nothing verified uses, or package main, none of which is translated), and
// then a proof about the constant is false for Go. So the translator reads
// the Go files of the module that import the package (not only the ones
// that the package imports: an importer is not a dependency), and a
// variable that one of them can write, or whose memory one of them can
// reach, is not a constant: a use of it is an error with the place of the
// write.
//
// The check is on the syntax, so it is conservative: a name of the import
// that a local name shadows counts too, and so does a file that a build
// constraint leaves out. What it counts as a write of v (an exported
// variable of the package, named N.v, or v after a dot import):
//   - the root of the left side of an assignment, of ++ and --, of the key
//     and the value of a range with =, and of the first argument of delete
//     and clear (N.v, N.v.f, N.v[i], *N.v, N.v[i:j] and their mixes);
//   - &N.v (and of a place inside it): a pointer can write it later;
//   - the receiver of a method call (N.v.M(), N.v.f.M()): a method with a
//     pointer receiver writes it, unless v is an interface value;
//   - any use of a variable whose value holds memory (a slice, a map, a
//     pointer, a channel, an interface, error included, or a struct or an
//     array that holds one; a variable of type error whose value is
//     errors.New with a constant is the one exception): the importer can
//     keep it and write the memory later.
//
// The files of the module are the .go files under the directory of its
// go.mod file, also in testdata and in directories whose names start with _
// or . (go build ./... leaves them out, but a package there can be imported
// by its path) and in symlinked directories, but not _test.go files (a test
// is not a part of the program), vendor and nested modules (other
// modules). A package of another module that imports this one, go:linkname, reflection and assembly can write a variable too: that
// is an assumption of the model (docs/trust.md), the same as for the
// variables of the standard library (io.EOF).

// extWrite is the place of a write of a variable from another package.
type extWrite struct {
	pos token.Position
	// what says what the write is, for the message.
	what string
}

// moduleFiles gives the Go files of the module at root that are not tests,
// with their syntax, parsed once in a session.
func (t *translator) moduleFiles(root string) ([]*ast.File, *token.FileSet) {
	if sh := t.opts.shared; sh != nil {
		if sh.modFiles == nil {
			sh.modFiles = map[string][]*ast.File{}
		}
		if fs, ok := sh.modFiles[root]; ok {
			return fs, sh.modFset
		}
		if sh.modFset == nil {
			sh.modFset = token.NewFileSet()
		}
		fs := parseModuleFiles(root, sh.modFset)
		sh.modFiles[root] = fs
		return fs, sh.modFset
	}
	fset := token.NewFileSet()
	return parseModuleFiles(root, fset), fset
}

// parseModuleFiles parses the files of the module at root (see above). A
// file that does not parse is skipped: go build rejects it.
func parseModuleFiles(root string, fset *token.FileSet) []*ast.File {
	var out []*ast.File
	walkModule(root, func(path, name string) {
		if f := parseModuleFile(fset, path, name); f != nil {
			out = append(out, f)
		}
	})
	return out
}

// walkModule calls visit for each file of the module at root (see above), with
// its path and its name.
func walkModule(root string, visit func(path, name string)) {
	seen := map[string]bool{}
	var walk func(dir string)
	walk = func(dir string) {
		// A symlinked directory is read once, by its real path (issue
		// #740): a package in it can be imported by its path.
		real, err := filepath.EvalSymlinks(dir)
		if err != nil || seen[real] {
			return
		}
		seen[real] = true
		entries, err := os.ReadDir(dir)
		if err != nil {
			return
		}
		for _, e := range entries {
			path := filepath.Join(dir, e.Name())
			isDir := e.IsDir()
			if e.Type()&os.ModeSymlink != 0 {
				st, err := os.Stat(path)
				if err != nil {
					continue
				}
				isDir = st.IsDir()
			}
			if isDir {
				// vendor holds other modules, and so does a directory with
				// a go.mod file. A directory that go build ./... leaves out
				// (testdata, _x, .x) is read: a package in it can still be
				// imported by its path (issue #740).
				if e.Name() == "vendor" {
					continue
				}
				if st, err := os.Stat(filepath.Join(path, "go.mod")); err == nil && !st.IsDir() {
					continue
				}
				walk(path)
				continue
			}
			visit(path, e.Name())
		}
	}
	walk(root)
}

// isProgramFile tells if go build reads a file with this name: not a test, and
// not a name that starts with _ or .
func isProgramFile(name string) bool {
	return strings.HasSuffix(name, ".go") && !strings.HasSuffix(name, "_test.go") && !strings.HasPrefix(name, ".") && !strings.HasPrefix(name, "_")
}

// parseModuleFile parses the Go file path if go build reads it (isProgramFile)
// and it imports a package.
func parseModuleFile(fset *token.FileSet, path, name string) *ast.File {
	if !isProgramFile(name) {
		return nil
	}
	src, err := os.ReadFile(path)
	if err != nil {
		return nil
	}
	// Only the files that import a package are read in full; the imports
	// are enough to skip the others.
	f, err := parser.ParseFile(fset, path, src, parser.ImportsOnly)
	if err != nil || len(f.Imports) == 0 {
		return nil
	}
	f, err = parser.ParseFile(fset, path, src, parser.SkipObjectResolution)
	if err != nil {
		return nil
	}
	return f
}

// externalWrites gives, for each package-level variable of the package
// that a file of another package of the module can write, the first place
// of a write. It is computed once for a translator.
func (t *translator) externalWrites() map[string]extWrite {
	if t.extWrites != nil {
		return t.extWrites
	}
	t.extWrites = map[string]extWrite{}
	if t.opts.Lib || t.opts.Dir == "" || t.pkg == nil || isStdPath(t.pkg.Path()) {
		return t.extWrites
	}
	root := moduleRoot(t.opts.Dir)
	if root == "" {
		return t.extWrites
	}
	ownDir, _ := filepath.Abs(t.opts.Dir)
	files, fset := t.moduleFiles(root)
	// The import path as the go command and the importers have it (the
	// type checker can have another path for the package).
	path := t.opts.sourcePkgPath
	if path == "" {
		path = t.opts.PkgPath
	}
	vars := map[string]*types.Var{}
	for _, n := range t.pkg.Scope().Names() {
		if v, ok := t.pkg.Scope().Lookup(n).(*types.Var); ok && v.Exported() {
			vars[n] = v
		}
	}
	if len(vars) == 0 {
		return t.extWrites
	}
	for _, f := range files {
		file := fset.Position(f.Pos()).Filename
		if filepath.Dir(file) == ownDir {
			continue // a file of the package (its own writes are pkgVars')
		}
		for _, imp := range f.Imports {
			p, err := strconv.Unquote(imp.Path.Value)
			if err != nil || p != path {
				continue
			}
			name := t.pkg.Name()
			if imp.Name != nil {
				name = imp.Name.Name
			}
			if name == "_" {
				continue
			}
			t.scanWrites(f, fset, name, vars, root)
		}
	}
	return t.extWrites
}

// scanWrites records the writes in f of the variables vars of the package,
// which f imports with the name name ("." for a dot import).
func (t *translator) scanWrites(f *ast.File, fset *token.FileSet, name string, vars map[string]*types.Var, root string) {
	// varOf gives the variable that e names (N.v, or v after a dot import).
	varOf := func(e ast.Expr) string {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if id, ok := x.X.(*ast.Ident); ok && name != "." && id.Name == name && vars[x.Sel.Name] != nil {
				return x.Sel.Name
			}
		case *ast.Ident:
			if name == "." && vars[x.Name] != nil {
				return x.Name
			}
		}
		return ""
	}
	// rootVar gives the variable at the root of the place e.
	rootVar := func(e ast.Expr) string {
		for {
			if v := varOf(e); v != "" {
				return v
			}
			switch x := ast.Unparen(e).(type) {
			case *ast.SelectorExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.IndexListExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			case *ast.SliceExpr:
				e = x.X
			default:
				return ""
			}
		}
	}
	add := func(v string, at ast.Node, what string) {
		if v == "" {
			return
		}
		if _, ok := t.extWrites[v]; ok {
			return
		}
		pos := fset.Position(at.Pos())
		if rel, err := filepath.Rel(root, pos.Filename); err == nil {
			pos.Filename = rel
		}
		t.extWrites[v] = extWrite{pos: pos, what: what}
	}
	addPlace := func(e ast.Expr, what string) {
		add(rootVar(e), e, what)
	}
	ast.Inspect(f, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			if n.Tok != token.DEFINE {
				for _, l := range n.Lhs {
					addPlace(l, "an assignment")
				}
			}
		case *ast.IncDecStmt:
			addPlace(n.X, "an assignment")
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				if n.Key != nil {
					addPlace(n.Key, "an assignment")
				}
				if n.Value != nil {
					addPlace(n.Value, "an assignment")
				}
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				addPlace(n.X, "its address")
			}
		case *ast.CallExpr:
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok && (id.Name == "delete" || id.Name == "clear") && len(n.Args) > 0 {
				addPlace(n.Args[0], "an assignment")
			}
			if sel, ok := ast.Unparen(n.Fun).(*ast.SelectorExpr); ok {
				if v := rootVar(sel.X); v != "" && !types.IsInterface(vars[v].Type()) {
					add(v, sel, "a method call on it")
				}
			}
		case *ast.SliceExpr:
			// A slice of an array shares its memory; a string is the only
			// value whose slice does not.
			if v := rootVar(n.X); v != "" {
				if b, ok := vars[v].Type().Underlying().(*types.Basic); !ok || b.Info()&types.IsString == 0 {
					add(v, n, "a slice of it")
				}
			}
		case *ast.SelectorExpr, *ast.Ident:
			if v := varOf(n.(ast.Expr)); v != "" && t.varHoldsMemory(vars[v]) {
				add(v, n, "a use of its memory")
			}
			if sel, ok := n.(*ast.SelectorExpr); ok {
				// A method value (a.Box.Inc, not called) takes the address
				// of the receiver too.
				if v, isMethod := methodOnVar(sel, rootVar, vars); isMethod {
					add(v, sel, "a method value of it")
				}
			}
		}
		return true
	})
}

// holdsMemory tells if a value of type ty holds memory that a copy shares:
// a slice, a map, a pointer, a channel, or an interface (error too: its
// dynamic value can be a pointer, issue #741), or an array or a struct that
// holds one.
func holdsMemory(ty types.Type, seen map[types.Type]bool) bool {
	ty = types.Unalias(ty)
	if seen[ty] {
		return false
	}
	seen[ty] = true
	switch u := ty.Underlying().(type) {
	case *types.Slice, *types.Map, *types.Pointer, *types.Chan:
		return true
	case *types.Interface:
		// error too: an error type of the package can be a pointer (issue
		// #741); varHoldsMemory exempts a sentinel of errors.New.
		return true
	case *types.Array:
		return holdsMemory(u.Elem(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if holdsMemory(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}

// checkExternalWrites rejects each declaration of package-level variables
// with one that another package of the module writes. It gives the
// declarations that it rejects.
func (t *translator) checkExternalWrites(decls []*ast.GenDecl) map[*ast.ValueSpec]bool {
	ext := t.externalWrites()
	bad := map[*ast.ValueSpec]bool{}
	if len(ext) == 0 {
		return bad
	}
	for _, d := range decls {
		for _, s := range d.Specs {
			vs := s.(*ast.ValueSpec)
			var names []string
			for _, n := range vs.Names {
				if _, ok := ext[n.Name]; ok {
					names = append(names, n.Name)
				}
			}
			if len(names) == 0 {
				continue
			}
			sort.Strings(names)
			w := ext[names[0]]
			t.unsupportedFix(vs, "a package-level variable that another package of the module writes",
				"the package-level variable "+names[0]+", which another package of the module can write ("+w.what+" at "+w.pos.String()+"). The model of package "+t.pkg.Name()+" would take it as a constant, and a proof about it would not hold for Go (issue #721)",
				"Change it only through a function of package "+t.pkg.Name()+" (then it is a variable that changes, issue #134), or make it a constant")
			bad[vs] = true
		}
	}
	return bad
}

// exportedConstVars gives the exported package-level variables that the
// model gen has as constants, sorted.
func (t *translator) exportedConstVars(gen string) []string {
	var out []string
	for obj, l := range t.pkgVarNames {
		if obj.Exported() && strings.Contains(gen, "def "+l+" :") {
			out = append(out, obj.Name())
		}
	}
	sort.Strings(out)
	return out
}

// methodOnVar tells if sel is a method of a value at a place of a variable
// of vars (N.v.M, N.v.f.M, N.v[i].M), whose type is not an interface. rootVar
// gives the variable of a place. If the type of the place is not known, it
// says yes.
func methodOnVar(sel *ast.SelectorExpr, rootVar func(ast.Expr) string, vars map[string]*types.Var) (string, bool) {
	v := rootVar(sel.X)
	if v == "" {
		return "", false
	}
	pkg := vars[v].Pkg()
	// typeOf gives the type of the place e under v, or nil.
	var typeOf func(e ast.Expr) types.Type
	typeOf = func(e ast.Expr) types.Type {
		e = ast.Unparen(e)
		if x, ok := e.(*ast.SelectorExpr); ok && rootVar(x.X) == "" {
			return vars[v].Type() // N.v
		}
		if _, ok := e.(*ast.Ident); ok {
			return vars[v].Type() // v after a dot import
		}
		switch x := e.(type) {
		case *ast.SelectorExpr:
			base := typeOf(x.X)
			if base == nil {
				return nil
			}
			fv, ok := fieldOrMethod(base, pkg, x.Sel.Name).(*types.Var)
			if !ok {
				return nil
			}
			return fv.Type()
		case *ast.IndexExpr:
			base := typeOf(x.X)
			if base == nil {
				return nil
			}
			if p, ok := base.Underlying().(*types.Pointer); ok {
				base = p.Elem()
			}
			switch u := base.Underlying().(type) {
			case *types.Array:
				return u.Elem()
			case *types.Slice:
				return u.Elem()
			case *types.Map:
				return u.Elem()
			}
		case *ast.StarExpr:
			if base := typeOf(x.X); base != nil {
				if p, ok := base.Underlying().(*types.Pointer); ok {
					return p.Elem()
				}
			}
		}
		return nil
	}
	ty := typeOf(sel.X)
	if ty == nil {
		return v, true
	}
	if types.IsInterface(ty) {
		return "", false
	}
	_, isFunc := fieldOrMethod(ty, pkg, sel.Sel.Name).(*types.Func)
	return v, isFunc
}

// fieldOrMethod gives the field or the method name of a value of type ty.
func fieldOrMethod(ty types.Type, pkg *types.Package, name string) types.Object {
	obj, _, _ := types.LookupFieldOrMethod(ty, true, pkg, name)
	return obj
}

// varHoldsMemory tells if the value of the package-level variable v can hold
// memory that another package can write: its type does (holdsMemory),
// except for a variable of type error whose value is errors.New with a
// constant (issue #741). An error type of the package can be a pointer,
// which a type assertion or errors.As gives to the importer; the dynamic
// type of errors.New, *errors.errorString, has no field that another
// package can write. The exception is for the variable's own type only: an
// error in a field or an element counts as memory.
func (t *translator) varHoldsMemory(v *types.Var) bool {
	if !isError(v.Type()) {
		return holdsMemory(v.Type(), map[types.Type]bool{})
	}
	for _, f := range t.files {
		for _, d := range f.Decls {
			gd, ok := d.(*ast.GenDecl)
			if !ok || gd.Tok != token.VAR {
				continue
			}
			for _, sp := range gd.Specs {
				vs := sp.(*ast.ValueSpec)
				for i, n := range vs.Names {
					if t.info.Defs[n] == v {
						return len(vs.Values) != len(vs.Names) || !isSentinelInit(t.info, vs.Values[i])
					}
				}
			}
		}
	}
	return true
}
