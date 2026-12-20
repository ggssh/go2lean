package diff

import (
	"bytes"
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestHeapInputs runs the differential test on testdata/heapin (issue
// #327): the functions take pointers to nodes of a list, a tree and a
// counter, and the test makes the nodes that they point to, in Go and in the
// model. Go and the model must give the same results, the same panics, and
// the same nodes after the call.
func TestHeapInputs(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "heapin"), Options{LeanDir: lean, Cases: 40, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// Only the function with an array of pointers in its type is skipped, and
	// the report says why. The register with a slice of pointers (Reg) runs.
	if len(rep.Skipped) != 1 || rep.Skipped[0] != "Peek" {
		t.Errorf("skipped %v, want [Peek]", rep.Skipped)
	}
	var out bytes.Buffer
	rep.Print(&out, "heapin")
	if !strings.Contains(out.String(), "skipped Peek: the test cannot make a heap for its pointers: the field Pair of Fixed is [2]*Node") {
		t.Errorf("the report does not say why Peek is skipped:\n%s", &out)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}

// TestHeapInputsDefect checks that the differential test with a heap finds a
// write that the model loses through a pointer argument: the results are
// the same but the nodes are not.
func TestHeapInputsDefect(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "heapin"), Options{LeanDir: lean, Cases: 20, Seed: 2, Defect: "heap-drop-write"})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Mismatches) == 0 {
		t.Fatal("the differential test did not find the lost writes")
	}
	// A write to an argument shows in the nodes after the call: a function
	// that returns nothing (Bump) differs only there.
	found := false
	for _, m := range rep.Mismatches {
		if strings.HasPrefix(m.Call, "Bump(") && strings.Contains(m.Go, " | ") {
			found = true
		}
	}
	if !found {
		t.Errorf("no difference in the nodes after Bump: %v", rep.Mismatches)
	}
}

// TestHeapInputsShape checks the heaps that the test makes: each pointer is
// nil or a node made before the node that holds it (so no cycle), and the
// cases have the aliases, the nil pointers and the shared tails that the
// issue asks for.
func TestHeapInputsShape(t *testing.T) {
	t.Parallel()
	res, err := translate.Dir(filepath.Join("testdata", "heapin"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	calls, skipped, reasons := makeCalls(res, Options{Cases: 60, Seed: 1}, "")
	testPkgMu.Unlock()
	if len(skipped) != 1 || skipped[0] != "Peek" || !strings.Contains(reasons["Peek"], "Pair") {
		t.Errorf("skipped %v %v", skipped, reasons)
	}
	var nilArgs, aliases, shared, sliceCells, nilElems, dupElems int
	for _, c := range calls {
		if c.scn == nil {
			continue
		}
		points := map[int]int{} // the number of pointers to each cell
		for i, cell := range c.scn.cells {
			for _, f := range cell.fields {
				refs := []int{f.ref}
				switch {
				case f.slice:
					refs = f.elems
					sliceCells++
					elemsSeen := map[int]bool{}
					for _, e := range f.elems {
						if e < 0 {
							nilElems++
						} else if elemsSeen[e] {
							dupElems++
						}
						elemsSeen[e] = true
					}
				case !f.ptr:
					continue
				}
				for _, ref := range refs {
					if ref >= i {
						t.Fatalf("%s: cell %d points to cell %d, which is not before it", callString(c.fn, c.args), i, ref)
					}
					if ref >= 0 {
						points[ref]++
					}
				}
			}
		}
		seen := map[int]bool{}
		for _, a := range c.args {
			if !a.ptr {
				continue
			}
			switch {
			case a.cell < 0:
				nilArgs++
			case seen[a.cell]:
				aliases++
			}
			if a.cell >= 0 {
				seen[a.cell] = true
				points[a.cell]++
			}
		}
		for _, n := range points {
			if n > 1 {
				shared++
				break
			}
		}
	}
	t.Logf("%d calls: %d nil arguments, %d aliased arguments, %d heaps with a node that two pointers share", len(calls), nilArgs, aliases, shared)
	t.Logf("%d slices of pointers: %d nil elements, %d nodes held twice by one slice", sliceCells, nilElems, dupElems)
	if sliceCells == 0 || nilElems == 0 || dupElems == 0 {
		t.Errorf("the heaps lack a slice case: %d slices, %d nil elements, %d repeated nodes", sliceCells, nilElems, dupElems)
	}
	if nilArgs == 0 || aliases == 0 || shared == 0 {
		t.Errorf("the heaps lack a case: %d nil arguments, %d aliased arguments, %d shared nodes", nilArgs, aliases, shared)
	}
}

// TestHeapInputWhy checks the reasons that a type is not made.
func TestHeapInputWhy(t *testing.T) {
	t.Parallel()
	res, err := translate.Dir(filepath.Join("testdata", "heapin"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	defer testPkgMu.Unlock()
	testPkg = res.Package
	why := map[string]string{}
	for _, s := range res.Structs {
		if n := translate.HeapPtrElem(types.NewPointer(s.Type())); n != nil {
			why[s.Name()] = heapInputWhy(n)
		}
	}
	for name, want := range map[string]string{"Node": "", "Tree": "", "Counter": "", "Reg": "", "Fixed": "the field Pair of Fixed is [2]*Node"} {
		got := why[name]
		if want == "" && got != "" || want != "" && !strings.Contains(got, want) {
			t.Errorf("heapInputWhy(%s) = %q, want %q", name, got, want)
		}
	}
}

// TestHeapLiteral reads the pointer literals of go2lean refute: the cells
// that -cell makes, &T{…} in an argument, nil, and the errors.
func TestHeapLiteral(t *testing.T) {
	t.Parallel()
	res, err := translate.Dir(filepath.Join("testdata", "heapin"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	defer testPkgMu.Unlock()
	testPkg = res.Package
	byName := map[string]*types.Func{}
	for _, f := range res.Funcs {
		byName[f.Name] = f.Obj
	}
	ptr := func(fn string, i int) types.Type {
		return allParams(byName[fn].Type().(*types.Signature))[i].Type()
	}
	lc := &litConv{scn: &heapScenario{lit: true}}
	for _, d := range []string{"t=&Node{Val: 3, Tag: \"x\"}", "a=&Node{Val: 1, Next: t}"} {
		if err := lc.declare(res.Package, d); err != nil {
			t.Fatal(err)
		}
	}
	// The shared tail: a's Next is the cell t, not a copy of it.
	l, err := lc.read(res.Package, "&Node{Val: 7, Next: a}", ptr("Cons", 0))
	if err != nil {
		t.Fatal(err)
	}
	m, err := lc.read(res.Package, "a", ptr("Cons", 0))
	if err != nil {
		t.Fatal(err)
	}
	n, err := lc.read(res.Package, "nil", ptr("Cons", 0))
	if err != nil {
		t.Fatal(err)
	}
	if len(lc.scn.cells) != 3 || l.cell != 2 || m.cell != 1 || n.cell != -1 {
		t.Errorf("%d cells, pointers %d %d %d; want 3 cells, pointers 2 1 -1", len(lc.scn.cells), l.cell, m.cell, n.cell)
	}
	if f := lc.scn.cells[1].fields[2]; !f.ptr || f.ref != 0 {
		t.Errorf("a.Next = %+v, want the cell 0", f)
	}
	args := []value{l, m, n}
	lc.scn.showArgs(args)
	if want := `Node#0{7 "" Node#1{1 "" Node#2{3 "x" nil}}}`; args[0].show != want {
		t.Errorf("show = %q, want %q", args[0].show, want)
	}
	if want := "Node#1"; args[1].show != want {
		t.Errorf("show of the alias = %q, want %q", args[1].show, want)
	}
	if args[2].leanLit != "(none : Option (Ref Node))" || args[1].leanLit != "(some (⟨1⟩ : Ref Node))" {
		t.Errorf("leanLit = %q, %q", args[2].leanLit, args[1].leanLit)
	}
	mem := lc.scn.leanMem("m", "Mem")
	if !strings.Contains(mem, "(s_Node.alloc ({ Val := (1 : Int64), Tag := (GoString.ofList []), Next := (some (⟨0⟩ : Ref Node)) } : Node)).2") {
		t.Errorf("the state does not have a with its tail:\n%s", mem)
	}
	for _, tc := range []struct{ src, err string }{
		{"b", "undefined: b"},
		{"&Counter{}", "not *Node"},
		{"new(Node)", "is not a pointer that go2lean refute can make"},
	} {
		if _, err := lc.read(res.Package, tc.src, ptr("Cons", 0)); err == nil || !strings.Contains(err.Error(), tc.err) {
			t.Errorf("%s: error %v, want %q", tc.src, err, tc.err)
		}
	}
	if err := lc.declare(res.Package, "Len=&Node{}"); err == nil || !strings.Contains(err.Error(), "already used") {
		t.Errorf("a cell named Len: %v", err)
	}
	// Without a heap, a pointer to a marked type is an error, not a panic.
	if _, err := literal(res.Package, "&Node{}", ptr("Cons", 0)); err == nil || !strings.Contains(err.Error(), "needs the heap") {
		t.Errorf("a pointer without a heap: %v", err)
	}
}

// TestHeapSliceLiteral reads a register whose slice of pointers holds a node
// twice, a nil, and a new node (issue #559): the slice keeps the identity of
// the nodes, and the cells they point to are made before the register.
func TestHeapSliceLiteral(t *testing.T) {
	t.Parallel()
	res, err := translate.Dir(filepath.Join("testdata", "heapin"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	defer testPkgMu.Unlock()
	testPkg = res.Package
	var count types.Type
	for _, f := range res.Funcs {
		if f.Name == "Count" {
			count = allParams(f.Obj.Type().(*types.Signature))[0].Type()
		}
	}
	lc := &litConv{scn: &heapScenario{lit: true}}
	if err := lc.declare(res.Package, "n=&Node{Val: 4}"); err != nil {
		t.Fatal(err)
	}
	v, err := lc.read(res.Package, "&Reg{Items: []*Node{n, nil, n, &Node{Val: 6}}}", count)
	if err != nil {
		t.Fatal(err)
	}
	if len(lc.scn.cells) != 3 || v.cell != 2 {
		t.Fatalf("%d cells, register %d; want 3 cells, register 2", len(lc.scn.cells), v.cell)
	}
	f := lc.scn.cells[2].fields[0]
	if !f.slice || len(f.elems) != 4 || f.elems[0] != 0 || f.elems[1] != -1 || f.elems[2] != 0 || f.elems[3] != 1 {
		t.Errorf("Items = %+v, want [0 -1 0 1]", f)
	}
	args := []value{v}
	lc.scn.showArgs(args)
	if want := `Reg#0{[Node#1{4 "" nil} nil Node#1 Node#2{6 "" nil}]}`; args[0].show != want {
		t.Errorf("show = %q, want %q", args[0].show, want)
	}
	mem := lc.scn.leanMem("m", "Mem")
	if want := "Items := (Slice.ofList [(some (⟨0⟩ : Ref Node)), (none : Option (Ref Node)), (some (⟨0⟩ : Ref Node)), (some (⟨1⟩ : Ref Node))] : (Slice (Option (Ref Node))))"; !strings.Contains(mem, want) {
		t.Errorf("the state does not hold the slice of pointers:\n%s", mem)
	}
	// An element of the wrong node type is an error.
	if _, err := lc.read(res.Package, "&Reg{Items: []*Node{&Counter{}}}", count); err == nil {
		t.Error("a Counter in the items of a register is accepted")
	}
}
