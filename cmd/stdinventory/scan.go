package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/kitproj/go2lean/internal/reflectmeta"
)

type pkg struct {
	ImportPath, Name, Dir, Export string
	GoFiles                       []string
	DepOnly, Standard             bool
}

// Use the compiler's export data for the same platform and build tags as
// the source files selected by go list. Never fall back to host imports.
func packages(dir, pattern string) ([]pkg, types.Importer, error) {
	cmd := exec.Command(filepath.Join(runtime.GOROOT(), "bin", "go"), "list", "-buildvcs=false", "-deps", "-export", "-json=Name,ImportPath,Dir,Export,GoFiles,DepOnly,Standard", pattern)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOOS=linux", "GOARCH=amd64", "CGO_ENABLED=0", "GOAMD64=v1", "GOTOOLCHAIN=local", "GOFLAGS=", "GOWORK=off")
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, nil, fmt.Errorf("go list %s in %s: %w: %s", pattern, dir, err, stderr.String())
	}
	exports := map[string]string{}
	var roots []pkg
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p pkg
		if err := dec.Decode(&p); err != nil {
			return nil, nil, err
		}
		exports[p.ImportPath] = p.Export
		if !p.DepOnly {
			roots = append(roots, p)
		}
	}
	if len(roots) == 0 {
		return nil, nil, fmt.Errorf("no packages in %s", dir)
	}
	imp := importer.ForCompiler(token.NewFileSet(), "gc", func(path string) (io.ReadCloser, error) {
		file := exports[path]
		if file == "" {
			return nil, fmt.Errorf("missing export data for %s", path)
		}
		return os.Open(file)
	})
	return roots, imp, nil
}

func public(path string) bool {
	for _, part := range strings.Split(path, "/") {
		if part == "internal" || part == "vendor" {
			return false
		}
	}
	return true
}

func named(t types.Type) *types.Named {
	t = types.Unalias(t)
	if p, ok := t.(*types.Pointer); ok {
		t = types.Unalias(p.Elem())
	}
	n, _ := t.(*types.Named)
	return n
}

func declarations(p *types.Package, rows map[string]*row) {
	add := func(name, kind string) {
		key := p.Path() + "." + name
		rows[key] = &row{Package: p.Path(), Name: name, Kind: kind, Status: "not yet"}
	}
	for _, name := range p.Scope().Names() {
		obj := p.Scope().Lookup(name)
		if !obj.Exported() {
			continue
		}
		switch obj.(type) {
		case *types.Func:
			add(name, "func")
		case *types.Builtin:
			add(name, "builtin")
		case *types.Const:
			add(name, "const")
		case *types.Var:
			add(name, "var")
		case *types.TypeName:
			add(name, "type")
		default:
			continue
		}
		// Count declared methods once, including those on a private type made
		// public through a package variable (e.g. encoding/binary.BigEndian).
		switch obj.(type) {
		case *types.Var, *types.TypeName:
		default:
			continue
		}
		n := named(obj.Type())
		if n == nil || n.Obj().Pkg() != p {
			continue
		}
		method := func(f *types.Func) {
			if f.Exported() {
				add(n.Obj().Name()+"."+f.Name(), "method")
			}
		}
		for i := 0; i < n.NumMethods(); i++ {
			method(n.Method(i))
		}
		if it, ok := n.Underlying().(*types.Interface); ok {
			for i := 0; i < it.NumExplicitMethods(); i++ {
				method(it.ExplicitMethod(i))
			}
		}
	}
}

func inventory() (map[string]*row, error) {
	roots, imp, err := packages(".", "std")
	if err != nil {
		return nil, err
	}
	rows := map[string]*row{}
	for _, p := range roots {
		if !p.Standard || p.Name == "main" || !public(p.ImportPath) {
			continue
		}
		t, err := imp.Import(p.ImportPath)
		if err != nil {
			return nil, err
		}
		declarations(t, rows)
	}
	return rows, nil
}

// Count call sites, not executions. Uses identifies the declaring object
// even for renamed imports, generic instantiations and promoted methods.
func callKey(e ast.Expr, info *types.Info) string {
	e = ast.Unparen(e)
	switch ix := e.(type) {
	case *ast.IndexExpr:
		e = ast.Unparen(ix.X)
	case *ast.IndexListExpr:
		e = ast.Unparen(ix.X)
	}
	var id *ast.Ident
	switch v := e.(type) {
	case *ast.SelectorExpr:
		id = v.Sel
	case *ast.Ident:
		id = v
	default:
		return ""
	}
	obj := info.Uses[id]
	if obj == nil || obj.Pkg() == nil {
		return ""
	}
	key := obj.Pkg().Path() + "."
	switch f := obj.(type) {
	case *types.Func:
		if recv := f.Type().(*types.Signature).Recv(); recv != nil {
			n := named(recv.Type())
			if n == nil {
				return ""
			}
			key += n.Obj().Name() + "."
		}
	case *types.Builtin:
	default:
		return ""
	}
	return key + obj.Name()
}

func calls(dir string, rows map[string]*row, survey bool) error {
	roots, imp, err := packages(dir, "./...")
	if err != nil {
		return err
	}
	for _, p := range roots {
		fs := token.NewFileSet()
		var files []*ast.File
		for _, name := range p.GoFiles {
			f, err := parser.ParseFile(fs, filepath.Join(p.Dir, name), nil, parser.SkipObjectResolution)
			if err != nil {
				return err
			}
			files = append(files, f)
		}
		cfg := types.Config{Importer: imp, Sizes: types.SizesFor("gc", "amd64")}
		info := types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}, Types: map[ast.Expr]types.TypeAndValue{}}
		if _, err := cfg.Check(p.ImportPath, fs, files, &info); err != nil {
			return err
		}
		initializers := reflectInitializerCalls(files, &info)
		for _, f := range files {
			ast.Inspect(f, func(n ast.Node) bool {
				if c, ok := n.(*ast.CallExpr); ok {
					key := callKey(c.Fun, &info)
					if r := rows[key]; r != nil {
						restricted := restrictedCall(key, c, &info)
						if known, initializer := initializers[c]; initializer {
							restricted = !known
						}
						if survey {
							r.Survey++
							if restricted {
								r.SurveyRestricted++
							}
						} else {
							r.Corpus++
							if restricted {
								r.CorpusRestricted++
							}
						}
					}
				}
				return true
			})
		}
	}
	return nil
}

// restrictedCall approximates restrictions on mapped calls using syntax and
// types. Examples include promoted writer calls and receiver ownership.
func restrictedCall(key string, c *ast.CallExpr, info *types.Info) bool {
	if strings.HasPrefix(key, "reflect.") {
		return !reflectKnown(c, info)
	}
	switch key {
	case "flag.FlagSet.Var":
		// The scan cannot establish ownership of the set and destination or
		// validate the String and Set method bodies.
		return true
	case "io.Writer.Write", "os.File.Write", "io.StringWriter.WriteString", "os.File.WriteString":
		sel, _ := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if s := info.Selections[sel]; s != nil {
			if len(s.Index()) > 1 {
				return true
			}
			// An interface can embed io.Writer without a promoted field.
			if key == "io.Writer.Write" {
				n := named(s.Recv())
				return n == nil || n.Obj().Pkg() == nil || n.Obj().Pkg().Path() != "io" || n.Obj().Name() != "Writer"
			}
		}
	}
	return false
}

// reflectInitializerCalls distinguishes closed immutable initializers
// from calls the translator rejects at package scope.
func reflectInitializerCalls(files []*ast.File, info *types.Info) map[*ast.CallExpr]bool {
	written := map[types.Object]bool{}
	mark := func(e ast.Expr) {
		if id, ok := ast.Unparen(e).(*ast.Ident); ok {
			written[info.Uses[id]] = true
		}
	}
	for _, f := range files {
		ast.Inspect(f, func(n ast.Node) bool {
			switch s := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range s.Lhs {
					mark(lhs)
				}
			case *ast.UnaryExpr:
				if s.Op == token.AND {
					mark(s.X)
				}
			case *ast.RangeStmt:
				if s.Tok == token.ASSIGN {
					mark(s.Key)
					mark(s.Value)
				}
			}
			return true
		})
	}
	known := map[*ast.CallExpr]bool{}
	for _, f := range files {
		for _, d := range f.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.VAR {
				continue
			}
			for _, s := range g.Specs {
				v := s.(*ast.ValueSpec)
				ast.Inspect(v, func(n ast.Node) bool {
					if c, ok := n.(*ast.CallExpr); ok && strings.HasPrefix(callKey(c.Fun, info), "reflect.") {
						known[c] = false
					}
					return true
				})
				if len(v.Names) != 1 || len(v.Values) != 1 {
					continue
				}
				obj := info.Defs[v.Names[0]]
				if obj == nil || obj.Exported() || written[obj] || !reflectmeta.IsType(obj.Type()) {
					continue
				}
				if from, _ := reflectmeta.Initializer(info, obj.Pkg(), v.Values[0]); from != nil && reflectKnown(from, info) {
					known[from] = true
					known[ast.Unparen(v.Values[0]).(*ast.CallExpr)] = true
				}
			}
		}
	}
	return known
}

// reflectKnown checks direct StructTag method calls, metadata constructors with
// represented operands, and metadata methods on the constructors' results.
func reflectKnown(c *ast.CallExpr, info *types.Info) bool {
	key := callKey(c.Fun, info)
	switch key {
	case "reflect.ValueOf", "reflect.TypeOf":
		if len(c.Args) != 1 {
			return false
		}
		operand := reflectmeta.ConcreteOperand(info, c.Args[0])
		if key == "reflect.TypeOf" && reflectmeta.ClosedTypeOf(info, operand) != nil {
			return true
		}
		tv := info.Types[operand]
		if tv.IsNil() {
			return true
		}
		if tv.Type == nil {
			return false
		}
		ty := types.Default(tv.Type)
		_, namedPointer := reflectmeta.NamedPointer(ty)
		return namedPointer || reflectSupported(ty)
	case "reflect.StructTag.Get", "reflect.StructTag.Lookup":
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return false
		}
		s := info.Selections[sel]
		return s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1
	case "reflect.Value.IsValid", "reflect.Value.Kind", "reflect.Value.Type",
		"reflect.Value.Bool", "reflect.Value.Int", "reflect.Value.Uint", "reflect.Value.String",
		"reflect.Type.Kind", "reflect.Type.Elem", "reflect.Type.Key", "reflect.Type.Len",
		"reflect.Type.Name", "reflect.Type.String", "reflect.Type.PkgPath", "reflect.Kind.String":
		sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
		if !ok {
			return false
		}
		s := info.Selections[sel]
		if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 {
			return false
		}
		inner, ok := ast.Unparen(sel.X).(*ast.CallExpr)
		return ok && reflectKnown(inner, info)
	}
	return false
}

// reflectSupported tells if Go2Lean.Reflect.Ty has a type.
func reflectSupported(t types.Type) bool {
	t = types.Unalias(t)
	if _, ok := t.(*types.Named); ok {
		return false
	}
	switch u := t.(type) {
	case *types.Basic:
		switch u.Kind() {
		case types.Bool, types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
			types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64, types.Uintptr,
			types.Float32, types.Float64, types.String:
			return true
		}
	case *types.Pointer:
		return reflectSupported(u.Elem())
	case *types.Slice:
		return reflectSupported(u.Elem())
	case *types.Array:
		return reflectSupported(u.Elem())
	case *types.Map:
		return reflectSupported(u.Key()) && reflectSupported(u.Elem())
	}
	return false
}
