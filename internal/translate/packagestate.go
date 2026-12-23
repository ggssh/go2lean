package translate

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"
)

const issuePackageHeap = 598

// A slot identifies the originating store or variable, even if several
// imports carry views of it. World is handled separately.
type packageSlot struct {
	path  string
	field string
}

type packageView struct {
	pkg  *types.Package
	name string
}

// depHeap marks even functions left out of the model. Initializers must not
// silently lose their effects just because such a function cannot translate.
func (t *translator) depHeap(fn *types.Func) *depModel {
	if !t.isDep(fn.Pkg()) {
		return nil
	}
	m := t.depModelOf(fn.Origin())
	if m.heap[funcKey(fn.Origin())] {
		return m
	}
	return nil
}

func (t *translator) usesHeap(fn *types.Func) bool {
	return t.heapFuncs[fn.Origin()] || t.depHeap(fn) != nil
}

// findPackageViews collects the imports used at direct sequential call
// sites. Their layouts are already known, since imports are acyclic.
func (t *translator) findPackageViews(funcs []*ast.FuncDecl) {
	t.packageViews = map[string]packageView{}
	pkgs := map[string]*types.Package{}
	for _, fd := range funcs {
		if t.scope.dropped[t.funcObj(fd)] || !t.heapFuncs[t.funcObj(fd)] {
			continue
		}
		if u := t.trustedState(fd); u != nil {
			maps.Copy(pkgs, u.deps)
		}
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit:
				return false
			case *ast.CallExpr:
				if fn := t.calledFunc(n); fn != nil {
					if m := t.depHeap(fn); m != nil && m.err == nil && m.kept[funcKey(fn.Origin())] {
						pkgs[fn.Pkg().Path()] = fn.Pkg()
					}
				}
			}
			return true
		})
	}
	for i, path := range slices.Sorted(maps.Keys(pkgs)) {
		// The prime distinguishes this name from fields derived from Go
		// identifiers. Reserve the generated name in memDecl as well.
		t.packageViews[path] = packageView{pkg: pkgs[path], name: fmt.Sprintf("packageView%d'", i+1)}
	}
}

func sortedPackageSlots(layout map[packageSlot]string) []packageSlot {
	return slices.SortedFunc(maps.Keys(layout), func(a, b packageSlot) int {
		if cmp := strings.Compare(a.path, b.path); cmp != 0 {
			return cmp
		}
		return strings.Compare(a.field, b.field)
	})
}

// packageFields adds each imported slot to Mem once. A field with a default
// and no type annotation takes its type from the default in the imported
// model, including when the Go type is private to the owning package.
func (t *translator) packageFields(b *strings.Builder, own map[packageSlot]string) {
	t.packageSlots = own
	used := map[string]bool{"world": true}
	for _, field := range own {
		used[field] = true
	}
	for _, view := range t.packageViews {
		used[view.name] = true
	}
	i := 0
	for _, path := range slices.Sorted(maps.Keys(t.packageViews)) {
		view := t.packageViews[path]
		m := t.opts.depModels[path]
		t.useDep(view.pkg)
		for _, slot := range sortedPackageSlots(m.slots) {
			if _, exists := t.packageSlots[slot]; exists {
				continue
			}
			i++
			field := fmt.Sprintf("imported%d", i)
			for used[field] {
				field += "'"
			}
			used[field] = true
			t.packageSlots[slot] = field
			fmt.Fprintf(b, "  %s := (default : %s.%s).%s\n", field, t.depModule(view.pkg), m.mem, m.slots[slot])
		}
	}
}

func (t *translator) packageProjections(b *strings.Builder) {
	for _, path := range slices.Sorted(maps.Keys(t.packageViews)) {
		view := t.packageViews[path]
		m := t.opts.depModels[path]
		get := []string{"world := h.world"}
		put := []string{"world := s.world"}
		for _, slot := range sortedPackageSlots(m.slots) {
			here, there := t.packageSlots[slot], m.slots[slot]
			get = append(get, there+" := h."+here)
			put = append(put, here+" := s."+there)
		}
		fmt.Fprintf(b, "\n@[go_simp, heap_simp] def %s.%s : Heap.Package %s %s.%s where\n", t.memName(), view.name, t.memName(), t.depModule(view.pkg), m.mem)
		fmt.Fprintf(b, "  get h := { %s }\n", strings.Join(get, ", "))
		fmt.Fprintf(b, "  put h s := { h with %s }\n", strings.Join(put, ", "))
		b.WriteString("  get_put _ _ := rfl\n  put_get _ := rfl\n  put_put _ _ _ := rfl\n  world_get _ := rfl\n")
	}
}

// packageValueType allows values with no reference to another package's
// storage in a cross-package heap call. In particular, the export importer
// does not retain //lean:heap directives on foreign pointer types.
func packageValueType(ty types.Type) bool {
	if _, ok := types.Unalias(ty).(*types.TypeParam); ok {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Array:
		return packageValueType(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if !packageValueType(u.Field(i).Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (t *translator) checkPackageCall(c *ast.CallExpr, fn *types.Func) bool {
	sig := fn.Origin().Signature()
	if sig.Recv() != nil || sig.TypeParams().Len() > 0 {
		t.unsupportedIn(c, "a cross-package heap call of a method or generic function", issuePackageHeap)
		return false
	}
	for _, tuple := range []*types.Tuple{sig.Params(), sig.Results()} {
		for i := 0; i < tuple.Len(); i++ {
			if !packageValueType(tuple.At(i).Type()) {
				t.unsupportedIn(c, "a cross-package heap call with a parameter or result that may carry shared memory", issuePackageHeap)
				return false
			}
		}
	}
	return true
}

func (f *funcCtx) liftPackage(c *ast.CallExpr, fn *types.Func, term string) string {
	t := f.t
	if t.depHeap(fn) == nil {
		return term
	}
	view, ok := t.packageViews[fn.Pkg().Path()]
	if !ok || !f.heap || f.pure || f.lit != nil {
		return t.unsupportedIn(c, "a cross-package heap call outside a sequential function body", issuePackageHeap)
	}
	if !t.checkPackageCall(c, fn) {
		return "sorry"
	}
	name := "_root_." + t.names().Namespace + "." + t.memName() + "." + view.name
	return "Heap.liftPackage " + name + " " + atom(term)
}

// checkPackageStartup rejects startup code that could change an imported
// slot before the caller's first run. This includes blank imports and
// declarations outside the contract's scope: Go always initializes them.
func (t *translator) checkPackageStartup() {
	if len(t.packageViews) == 0 {
		return
	}
	stateful := map[string]bool{}
	for path := range t.packageViews {
		stateful[path] = true
	}
	for slot := range t.packageSlots {
		if slot.path != t.opts.PkgPath {
			stateful[slot.path] = true
		}
	}
	reachesState := map[string]bool{}
	if t.opts.goPackages[t.opts.PkgPath].Dir == "" {
		t.unsupportedIn(t.files[0], "cross-package heap state without the Go import graph for initialization", issuePackageHeap)
		return
	}
	var visit func(string) bool
	visit = func(path string) bool {
		if reaches, seen := reachesState[path]; seen {
			return reaches
		}
		relatedImports := map[string]string{}
		for _, imported := range t.opts.goPackages[path].Imports {
			p := t.opts.goPackages[imported]
			if p.Dir != "" && !p.Standard && visit(imported) {
				relatedImports[imported] = p.Name
			}
		}
		if stateful[path] || len(relatedImports) > 0 {
			t.checkStartupCode(path, relatedImports)
		}
		reaches := stateful[path] || len(relatedImports) > 0
		reachesState[path] = reaches
		return reaches
	}
	visit(t.opts.PkgPath)
}

func (t *translator) checkStartupCode(path string, related map[string]string) {
	fset := token.NewFileSet()
	srcs, err := t.opts.readPackage(path)
	if err != nil {
		t.unsupportedIn(t.files[0], "cross-package heap state with unexamined initializers in "+path, issuePackageHeap)
		return
	}
	var files []*ast.File
	for _, name := range slices.Sorted(maps.Keys(srcs)) {
		f, err := parser.ParseFile(fset, name, srcs[name], 0)
		if err != nil {
			t.unsupportedIn(t.files[0], "cross-package heap state with unexamined initializers in "+path, issuePackageHeap)
			return
		}
		files = append(files, f)
	}
	for _, file := range files {
		aliases := map[string]bool{}
		for _, spec := range file.Imports {
			path, _ := strconv.Unquote(spec.Path.Value)
			if name, ok := related[path]; ok {
				if spec.Name != nil {
					name = spec.Name.Name
				}
				aliases[name] = true
			}
		}
		for _, decl := range file.Decls {
			var root ast.Node
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Recv == nil && d.Name.Name == "init" {
					root = d.Body
				}
			case *ast.GenDecl:
				if d.Tok == token.VAR {
					root = d
				}
			}
			if root == nil {
				continue
			}
			var unsupported ast.Node
			ast.Inspect(root, func(n ast.Node) bool {
				if unsupported != nil {
					return false
				}
				switch n := n.(type) {
				case *ast.CallExpr:
					// Even a local helper could reach an imported store.
					unsupported = n
				case *ast.SelectorExpr:
					if id, ok := n.X.(*ast.Ident); ok && aliases[id.Name] {
						unsupported = n
					}
				case *ast.Ident:
					if aliases["."] {
						unsupported = n
					}
				}
				return unsupported == nil
			})
			if unsupported != nil {
				what := "a call or imported state reference during package initialization (it may change imported heap state before the caller starts)"
				pos := fset.Position(unsupported.Pos())
				t.record(&Error{Pos: pos, Kind: Unsupported, Name: what, Issue: issuePackageHeap,
					Msg: fmt.Sprintf("unsupported: %s (issue #%d)", what, issuePackageHeap)})
			}
		}
	}
}
