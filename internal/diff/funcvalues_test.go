package diff

import (
	"cmp"
	"fmt"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"testing"
)

func TestFuncValues(t *testing.T) {
	t.Parallel()
	const cases = 16
	r, err := Run(filepath.Join("testdata", "funcvalues"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 6*cases || len(r.Failed)+len(r.Skipped)+len(r.Mismatches) != 0 || len(r.Unknown) != 2*cases {
		t.Fatalf("unexpected results: %+v", r)
	}
	for _, u := range r.Unknown {
		if !strings.HasPrefix(u.Call, "Ties") || !slices.Contains(u.Placeholders, "unstableOrder") || u.Go == "panic" || u.Lean == "panic" {
			t.Errorf("unexpected unknown: %+v", u)
		}
	}
	for _, name := range []string{"sortSliceStable", "slicesSortStableFunc", "sortSearch", "slicesIndexFunc", "slicesContainsFunc", "slicesDeleteFunc"} {
		if c := r.Coverage["Std."+name]; c == nil || c.Compared < cases {
			t.Errorf("%s: expected at least %d comparisons, got %+v", name, cases, c)
		}
	}
}

// A comparator may panic on pairs Go never compares (#668).
func TestPartialSortComparators(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var source strings.Builder
	source.WriteString(`import Go2Lean.Funcs
open Go2Lean

def input : Slice Int64 := .ofList [1, 2]

def compareDescending (panicOnSelf : Bool) (x y : Int64) : GoM GoInt :=
  if (x == y) == panicOnSelf then .error (.panic "comparison")
  else pure (if y < x then -1 else if x < y then 1 else 0)

def less (panicOnSelf : Bool) (x y : Int64) : GoM Bool := do
  let c ← compareDescending panicOnSelf x y
  return c < 0

def checkWitness (result : GoM (Slice Int64)) : IO Unit :=
  match result with
  | .ok s => unless s.data == input.data do throw (IO.userError "changed sort witness")
  | .error _ => throw (IO.userError "sort witness failed")
`)
	for _, op := range []struct {
		name, leanCmp string
		sort          func([]int, func(int, int) int)
	}{
		{"sortSlice", "less", func(a []int, cmp func(int, int) int) {
			sort.Slice(a, func(i, j int) bool { return cmp(a[i], a[j]) < 0 })
		}},
		{"sortSliceStable", "less", func(a []int, cmp func(int, int) int) {
			sort.SliceStable(a, func(i, j int) bool { return cmp(a[i], a[j]) < 0 })
		}},
		{"slicesSortFunc", "compareDescending", slices.SortFunc[[]int, int]},
		{"slicesSortStableFunc", "compareDescending", slices.SortStableFunc[[]int, int]},
	} {
		for _, panicOnSelf := range []bool{true, false} {
			a := []int{1, 2}
			recovered := func() (p any) {
				defer func() { p = recover() }()
				op.sort(a, func(x, y int) int {
					if (x == y) == panicOnSelf {
						panic("comparison")
					}
					return cmp.Compare(y, x)
				})
				return nil
			}()
			if panicOnSelf {
				if recovered != nil || !slices.Equal(a, []int{2, 1}) {
					t.Errorf("%s with self-comparison panic: slice %v, recovered %v", op.name, a, recovered)
				}
			} else if recovered != "comparison" {
				t.Errorf("%s with distinct-pair panic: recovered %v", op.name, recovered)
			}

			call := fmt.Sprintf("Std.%s input (%s %t)", op.name, op.leanCmp, panicOnSelf)
			fmt.Fprintf(&source, `
example : True := by
  fail_if_success
    have : ∃ e, %s = .error e := ⟨_, rfl⟩
  fail_if_success
    have : ∃ s, %s = .ok s := ⟨_, rfl⟩
  trivial

#eval checkWitness (%s)
`, call, call, call)
		}
	}
	out, err := runLeanFile(dir, source.String(), false)
	if err != nil {
		t.Fatalf("partial sort: %v\n%s", err, out)
	}
	if strings.Count(out, "GO2LEAN-PLACEHOLDER partialSort\n") != 8 {
		t.Fatalf("expected the partial sort placeholder for all eight calls:\n%s", out)
	}
}

// The two entry points used to be definitionally equal, so unfolding
// bypassed the weaker specification and proved a false tie order (#521).
func TestUnstableSortOpaque(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	const source = `import Go2Lean.Funcs
open Go2Lean

example (s : Slice Int64) (lt : Int64 → Int64 → GoM Bool)
    (cmp : Int64 → Int64 → GoM GoInt) : True := by
  fail_if_success
    have : Std.sortSlice s lt = Std.sortSliceStable s lt := by rfl
  fail_if_success
    have : Std.slicesSortFunc s cmp = Std.slicesSortStableFunc s cmp := by rfl
  trivial
`
	if out, err := runLeanFile(dir, source, false); err != nil {
		t.Fatalf("opaque sort: %v\n%s", err, out)
	}
}
