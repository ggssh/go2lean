package diff

import (
	"cmp"
	"fmt"
	"math"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// TestSlicesOrdModel supplements examples/collections with deliberate
// common prefixes, duplicate search hits, and failure paths beyond its
// contracts. Overflow is checked before Go allocates the result.
func TestSlicesOrdModel(t *testing.T) {
	t.Parallel()
	if strconv.IntSize != 64 {
		t.Skip("the model uses 64-bit int")
	}
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.SlicesOrd
import Go2Lean.Show
open Go2Lean

def report {α : Type} [GoShow α] (x : GoM α) : IO Unit := do
  match x with
  | .ok v => IO.println (goShow v)
  | .error (.panic msg) => IO.println ("panic " ++ msg)
  | _ => throw (IO.userError "unexpected exit")

def main : IO Unit := do
  let empty : Slice Int64 := default
  let a : Slice Int64 := Slice.ofList [-1, 2, 2, 4]
  let b : Slice Int64 := Slice.ofList [-1, 2, 3]
`)
	var want, labels []string
	check := func(expr string, result any) {
		fmt.Fprintf(&src, "  report (%s)\n", expr)
		labels = append(labels, expr)
		want = append(want, fmt.Sprint(result))
	}
	panicResult := func(f func()) (result string) {
		defer func() {
			if r := recover(); r != nil {
				result = fmt.Sprintf("panic %v", r)
			}
		}()
		f()
		t.Fatal("expected panic")
		return ""
	}
	a, b := []int{-1, 2, 2, 4}, []int{-1, 2, 3}
	check("Std.slicesCompare a b", slices.Compare(a, b))
	check("Std.slicesCompare b a", slices.Compare(b, a))
	check("Std.slicesCompare a a", slices.Compare(a, a))
	check("Std.slicesCompare empty a", slices.Compare(nil, a))
	check("Std.cmpLess (-1 : Int64) 2", cmp.Less(-1, 2))
	check("Std.slicesIsSorted a", sort.IntsAreSorted(a))
	for _, x := range []int{-2, 2, 3, 5} {
		i, found := slices.BinarySearch(a, x)
		call := fmt.Sprintf("Std.slicesBinarySearch a (%d)", x)
		check("Prod.fst <$> "+call, i)
		check("Prod.snd <$> "+call, found)
		check(fmt.Sprintf("Std.sortSearchOrd a (%d)", x), sort.SearchInts(a, x))
	}
	src.WriteString(`  let keys := Slice.ofList [GoString.ofList [0], GoString.ofList [128], GoString.ofList [255]]
`)
	keys := []string{"\x00", "\x80", "\xff"}
	check("Std.slicesIsSorted keys", sort.StringsAreSorted(keys))
	check("Std.sortSearchOrd keys (GoString.ofList [129])", sort.SearchStrings(keys, "\x81"))
	check("Std.slicesMin a", slices.Min(a))
	check("Std.slicesMax a", slices.Max(a))
	check("Std.slicesCompact a", slices.Compact(slices.Clone(a)))
	check("Std.slicesConcat (Slice.ofList [a, empty, b])", slices.Concat(a, nil, b))
	check("Std.slicesReplace a 1 3 b", slices.Replace(slices.Clone(a), 1, 3, b...))
	// Runtime bounds panic messages contain indices and capacities.
	// The model carries just the panic category.
	msg := panicResult(func() { _ = slices.Replace(slices.Clone(a), 3, 2, b...) })
	if !strings.Contains(msg, "slice bounds out of range") {
		t.Fatalf("unexpected bounds panic %q", msg)
	}
	check("Std.slicesReplace a 3 2 b", "panic slice bounds out of range")
	check("Std.slicesClip a", slices.Clip(a))
	check("Std.slicesGrow a 10", slices.Grow(a, 10))
	check("Std.slicesRepeat a 0", slices.Repeat(a, 0))
	check("Std.slicesRepeat a 2", slices.Repeat(a, 2))
	check("Std.slicesMin empty", panicResult(func() { _ = slices.Min([]int{}) }))
	check("Std.slicesMax empty", panicResult(func() { _ = slices.Max([]int{}) }))
	check("Std.slicesRepeat empty (-1)", panicResult(func() { _ = slices.Repeat([]int{}, -1) }))
	check("Std.slicesRepeat a Int64.maxValue", panicResult(func() { _ = slices.Repeat(a, math.MaxInt) }))
	check("Std.slicesGrow a (-1)", panicResult(func() { _ = slices.Grow(a, -1) }))
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSuffix(out, "\n"), "\n")
	if len(got) != len(want) {
		t.Fatalf("expected %d results, got %q", len(want), out)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("%s: Go %q Lean %q", labels[i], w, got[i])
		}
	}
}
