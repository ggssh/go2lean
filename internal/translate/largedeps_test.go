package translate

import (
	"fmt"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// The tests of issue #934 count work, and not time: the cost of the analysis
// does not grow with what the program does not use.

// TestDepWork checks what the analysis of a dependency computes: the summaries
// of the functions that the program calls, and no translation of the packages
// that the dependency imports.
func TestDepWork(t *testing.T) {
	var q strings.Builder
	q.WriteString("package q\n\nimport \"m/r\"\n\nfunc Used(s []int) []int { return r.Same(help(s)) }\n\nfunc help(s []int) []int { return s[1:] }\n\n")
	for i := range 50 {
		fmt.Fprintf(&q, "func Other%d(s []int) []int { return help(s) }\n\n", i)
	}
	dir := writeFiles(t, map[string]string{
		"go.mod": "module m\n\ngo 1.24\n",
		"p.go":   "package p\n\nimport \"m/q\"\n\nfunc F(s []int) int {\n\ta := q.Used(s)\n\treturn len(a)\n}\n",
		"q/q.go": q.String(),
		"r/r.go": "package r\n\nfunc Same(s []int) []int { return s }\n\ntype T struct{ X []int }\n\nfunc (t T) Get() []int { return t.X }\n",
	})
	s := NewSession()
	opts := Options{Dir: dir, PkgPath: "m", ModulePath: "m", Session: s}
	if err := loadPackages(&opts); err != nil {
		t.Fatal(err)
	}
	srcs, err := opts.readPackage("m")
	if err != nil {
		t.Fatal(err)
	}
	tr, err := check(srcs, opts)
	if err != nil {
		t.Fatal(err)
	}
	tr.findShareSums()
	sums := tr.opts.depPairs["m/q"]
	if sums == nil {
		t.Fatal("package q is not analysed")
	}
	if got := sums.runs; got == 0 || got > 6 {
		t.Errorf("the summaries of package q ran %d bodies, want those of Used and help", got)
	}
	if !sums.byKey["Used"].done || sums.byKey["Other1"].done {
		t.Error("want a summary of Used, and none of Other1")
	}
	// A function that something needs later gets its summary then.
	if sum, ok := sums.ofKey("Other1"); !ok || sum.size() == 0 {
		t.Error("Other1 has no summary")
	}
	if n := len(sums.t.opts.depModels); n != 0 {
		t.Errorf("the analysis of package q translated %d packages, want 0", n)
	}
}

// TestShareSumsOrder checks that the summary of a function does not depend on
// what is needed first, also if functions call each other.
func TestShareSumsOrder(t *testing.T) {
	const src = `package p

type N struct {
	next *N
	vals []int
}

func a(n *N, k int) *N {
	if k == 0 {
		return n
	}
	return b(n, k-1)
}

func b(n *N, k int) *N {
	n.vals = c(n).vals
	return a(n.next, k)
}

func c(n *N) *N {
	m := &N{next: n, vals: n.vals}
	return m
}

func d(n *N) *N { return a(c(n), 1) }
`
	text := func(order ...string) string {
		tr, err := check(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil {
			t.Fatal(err)
		}
		tr.findInOut(tr.funcDecls())
		sums := tr.newShareSums()
		for _, name := range order {
			sums.ofKey(name)
		}
		var b strings.Builder
		for _, f := range sums.funcs {
			sum, _ := sums.ofKey(f.fn.Name())
			fmt.Fprintf(&b, "%s:\n", f.fn.Name())
			for _, r := range sum.sorted() {
				fmt.Fprintf(&b, "  %q %q %v %v %v %v %v\n", r.a.path, r.b.path, r.exact, r.cell, r.param, r.aLong, r.bLong)
			}
		}
		return b.String()
	}
	want := text("a", "b", "c", "d")
	if strings.Count(want, "\n") < 8 {
		t.Fatalf("the functions share too little:\n%s", want)
	}
	for _, order := range [][]string{{"d", "c", "b", "a"}, {"c", "a"}, {"b"}} {
		if got := text(order...); got != want {
			t.Errorf("order %v gives\n%swant\n%s", order, got, want)
		}
	}
}

// TestSharesDuplicates checks that leaves that are equal, as a call through an
// interface with many implementations gives them, add no pairs: before, the
// pairs were quadratic in the number of the leaves.
func TestSharesDuplicates(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	count := func(leaves int) (n int) {
		s := newShareState()
		s.add(newShareIDs(), sharePair{a: sharePlace{v: x}, b: sharePlace{v: y}, exact: true})
		var v shareVal
		for i := range leaves {
			v.leaves = append(v.leaves,
				shareLeaf{dst: []string{".a"}, src: sharePlace{v: x}, exact: true, text: fmt.Sprint(i)},
				shareLeaf{dst: []string{".b"}, src: sharePlace{v: y}, exact: true, text: fmt.Sprint(i)})
		}
		s.lookup().shares(v, func(sharePair) { n++ })
		return n
	}
	if few, many := count(2), count(500); few == 0 || many != few {
		t.Errorf("%d pairs for 2 calls and %d for 500, want the same number", few, many)
	}
}

// TestShareStateClone checks that a copy of a state shares its pairs until one
// of the two changes.
func TestShareStateClone(t *testing.T) {
	ids, s := newShareIDs(), newShareState()
	p := sharePair{a: sharePlace{v: shareVar("x")}, b: sharePlace{v: shareVar("y")}, exact: true}
	s.add(ids, p)
	c := s.clone()
	if c.add(ids, p); c.tab != s.tab {
		t.Error("a pair that the state has makes a new table")
	}
	c.add(ids, sharePair{a: p.a, b: sharePlace{v: shareVar("z")}, exact: true})
	if s.size() != 1 || c.size() != 2 {
		t.Errorf("the sizes are %d and %d, want 1 and 2", s.size(), c.size())
	}
}

// TestFmtReachOnce checks that a walk goes through the types of the
// dependencies that implement an interface one time, whatever the number of
// places that hold the interface.
func TestFmtReachOnce(t *testing.T) {
	str := types.NewSignatureType(nil, nil, nil, nil, types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.String])), false)
	iface := types.NewInterfaceType([]*types.Func{types.NewFunc(token.NoPos, nil, "String", str)}, nil).Complete()
	pkg := types.NewPackage("example.com/p", "p")
	ls := []localType{{ty: types.Typ[types.Int], methods: map[string]bool{"String": true}, ifaces: []*types.Interface{iface}}}
	tr := &translator{pkg: pkg, localTypes: &ls, fmtMethodTypes: &[]methodType{}}
	n := 0
	w := &fmtWalk{seen: map[types.Type]bool{}, visit: func(types.Type) bool { return false }, local: func(*localType) bool { n++; return false }}
	for range 100 {
		tr.fmtReachInterface(iface, false, w)
	}
	// One time for the interface, and one time inside the type.
	if n == 0 || n > 2 {
		t.Errorf("the walk visits the type %d times, want at most 2", n)
	}
}

// TestWideTypes translates types that refer to each other in many ways (issue
// #983): a walk with no set of the types that it went through takes a time that
// is exponential in their number, and does not finish.
func TestWideTypes(t *testing.T) {
	var wide, deep strings.Builder
	wide.WriteString("package p\n\n")
	for i := range 20 {
		fmt.Fprintf(&wide, "type T%d struct {\n", i)
		for j := range 20 {
			fmt.Fprintf(&wide, "\tF%d *T%d\n", j, j)
		}
		wide.WriteString("\tN int\n}\n\n")
	}
	wide.WriteString("func Get(t T0) int { return t.N }\n")
	deep.WriteString("package p\n\ntype N0 struct{ n int }\n\n")
	for i := range 60 {
		fmt.Fprintf(&deep, "type N%d struct{ l, r *N%d }\n\n", i+1, i)
	}
	deep.WriteString("func Leaf(t N60) bool { return t.l == nil }\n")
	for name, src := range map[string]string{"wide": wide.String(), "deep": deep.String()} {
		if _, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{}); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	// The walks still see what is behind a type that they went through.
	pkg := types.NewPackage("p", "p")
	named := func(name string) *types.Named {
		return types.NewNamed(types.NewTypeName(token.NoPos, pkg, name, nil), nil, nil)
	}
	field := func(name string, ty types.Type) *types.Var { return types.NewField(token.NoPos, pkg, name, ty, false) }
	a, b, c := named("A"), named("B"), named("C")
	a.SetUnderlying(types.NewStruct([]*types.Var{field("b", types.NewPointer(b)), field("c", types.NewPointer(c))}, nil))
	b.SetUnderlying(types.NewStruct([]*types.Var{field("c", types.NewPointer(c))}, nil))
	c.SetUnderlying(types.NewStruct([]*types.Var{field("n", types.Typ[types.Int])}, nil))
	if containsRecursive(a, map[types.Type]bool{}) {
		t.Error("containsRecursive(A): C is in A two times, and does not contain itself")
	}
	c.SetUnderlying(types.NewStruct([]*types.Var{field("a", types.NewPointer(b)), field("m", types.NewMap(types.Typ[types.Int], types.Typ[types.Int]))}, nil))
	if !containsRecursive(a, map[types.Type]bool{}) || !containsMap(a, map[types.Type]bool{}) {
		t.Error("A contains C, which contains B again and a map")
	}
	pair := types.NewStruct([]*types.Var{field("x", types.NewSlice(types.Typ[types.Int])), field("y", types.NewSlice(types.Typ[types.Int]))}, nil)
	if !sysVal(pair) || sysVal(types.NewSlice(a)) {
		t.Error("sysVal: want true for two fields of one type, and false for a pointer")
	}
}
