package diff

import (
	"cmp"
	"fmt"
	"maps"
	"math"
	"math/rand"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"testing"
)

// TestSlicesValues compares the value models with compiled Go. Include
// duplicate extrema, invalid indices, repeated keys, and nil destinations.
func TestSlicesValues(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Slices
open Go2Lean Go2Lean.Std

abbrev Numbers := List Int64
abbrev Table := GoMap Int64 Int64

structure SliceObs where
  sorted : Numbers
  reversed : Numbers
  contained : Bool
  index : Int64
  equal : Bool
  first : Int64
  comparison : Int64
  inserted : Option Numbers
  deleted : Option Numbers
  deriving DecidableEq, Repr

def resultElements (result : GoM (Slice Int64)) : GoM (Option Numbers) :=
  match result with
  | .ok s => pure (some s.data.toList)
  | .error (.panic _) => pure none
  | .error e => throw e

def observe (a b : Slice Int64) (x y i j : Int64) : GoM SliceObs := do
  let sorted ← slicesSort (← slicesClone a)
  let rev ← slicesReverse a
  return ⟨sorted.data.toList, rev.data.toList, ← slicesContains a x, ← slicesIndex a x,
    ← slicesEqual a b, ← cmpOr a, ← cmpCompare x y,
    ← resultElements (slicesInsert a i b), ← resultElements (slicesDelete a i j)⟩

def checkSlice (k : Nat) (a b : Slice Int64) (x y i j : Int64) (want : SliceObs) : IO Unit := do
  match observe a b x y i j with
  | .ok got =>
    unless got == want do throw (IO.userError s!"case {k}: got {repr got}, want {repr want}")
  | .error e => throw (IO.userError s!"case {k}: {repr e}")

def table (live : Bool) (offset : Int64) (xs : Numbers) : Table :=
  if live then xs.foldl (fun m x => m.put x (x + offset)) GoMap.make else default

def checkMap (k : Nat) (dst src : Table) (want : Option (Bool × Nat × Numbers)) : IO Unit := do
  let result := (mapsClone dst).bind (fun m => mapsCopy m src)
  let got := match result with
    | .ok m => some (m.live, m.size, ([-1, 0, 1, 2] : Numbers).map (fun x => (m.get? x).getD 99))
    | .error _ => none
  unless got == want do throw (IO.userError s!"map case {k}: got {repr got}, want {repr want}")

def checkWords (xs : Slice GoString) (want : List GoString) : IO Unit := do
  match slicesSort xs with
  | .ok sorted =>
    unless sorted.data.toList == want do throw (IO.userError "incorrect byte order")
  | .error e => throw (IO.userError s!"sort.Strings: {repr e}")

def main : IO Unit := do
`)
	literal := func(xs []int64) string { return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ") }
	// A bad slice index must panic even when no elements are being added
	// or removed. Isolate each operation so the next observation still runs.
	outcome := func(f func() []int64) (out string) {
		defer func() {
			if recover() != nil {
				out = "none"
			}
		}()
		return "some " + literal(f())
	}
	type input struct {
		a, b []int64
		x, y int64
		i, j int
	}
	cases := []input{
		{nil, nil, 0, 0, 0, 0},
		{nil, nil, -1, 0, -1, -1},
		{nil, []int64{0}, 0, -1, 1, 1},
		{[]int64{0, 0}, []int64{0, 0}, 0, 0, 2, 2},
		{[]int64{0, 0, -1, 2, -1}, []int64{2, 1}, -1, -1, 1, 4},
		{[]int64{math.MaxInt64, math.MinInt64, math.MinInt64}, nil, math.MinInt64, math.MaxInt64, 0, 3},
		{[]int64{1}, nil, math.MaxInt64, math.MinInt64, math.MinInt64, math.MaxInt64},
		{[]int64{1, 2}, []int64{2, 1}, 3, 2, 2, 1},
	}
	rng := rand.New(rand.NewSource(512))
	for range 16 {
		values := func() []int64 {
			xs := make([]int64, rng.Intn(8))
			for i := range xs {
				xs[i] = int64(rng.Intn(5) - 2)
			}
			return xs
		}
		a, b := values(), values()
		cases = append(cases, input{a, b, int64(rng.Intn(5) - 2), int64(rng.Intn(5) - 2), rng.Intn(len(a)+3) - 1, rng.Intn(len(a)+3) - 1})
	}
	for k, tc := range cases {
		a, b := tc.a, tc.b
		sorted, rev := slices.Clone(a), slices.Clone(a)
		slices.Sort(sorted)
		slices.Reverse(rev)
		inserted := outcome(func() []int64 { return slices.Insert(slices.Clone(a), tc.i, b...) })
		deleted := outcome(func() []int64 { return slices.Delete(slices.Clone(a), tc.i, tc.j) })
		fmt.Fprintf(&src, "  checkSlice %d (.ofList %s) (.ofList %s) (%d) (%d) (%d) (%d) "+
			"⟨%s, %s, %t, %d, %t, %d, %d, %s, %s⟩\n",
			k, literal(a), literal(b), tc.x, tc.y, tc.i, tc.j, literal(sorted), literal(rev),
			slices.Contains(a, tc.x), slices.Index(a, tc.x), slices.Equal(a, b), cmp.Or(a...), cmp.Compare(tc.x, tc.y), inserted, deleted)
	}
	// sort.Strings orders raw bytes, including invalid UTF-8 and NUL.
	words := []string{"", "z", "\xff", "π", "z", "z\x00", "\xfe", "\x00", "πx"}
	wordList := func(xs []string) string {
		lits := make([]string, len(xs))
		for i, x := range xs {
			lits[i] = stringValue(x).leanLit
		}
		return "[" + strings.Join(lits, ", ") + "]"
	}
	for range 4 {
		rng.Shuffle(len(words), func(i, j int) { words[i], words[j] = words[j], words[i] })
		input := wordList(words)
		sort.Strings(words)
		fmt.Fprintf(&src, "  checkWords (.ofList %s) %s\n", input, wordList(words))
	}
	for k, tc := range []struct{ dst, src []int64 }{
		{nil, nil}, {nil, []int64{}}, {nil, []int64{1}}, {[]int64{}, nil},
		{[]int64{0, 1}, []int64{1, 1, 2}}, {[]int64{-1, 2}, []int64{-1, 0, 1, 2}},
	} {
		table := func(xs []int64, offset int64) map[int64]int64 {
			if xs == nil {
				return nil
			}
			m := make(map[int64]int64)
			for _, x := range xs {
				m[x] = x + offset
			}
			return m
		}
		dst, source := maps.Clone(table(tc.dst, 0)), table(tc.src, 10)
		result := func() (out string) {
			defer func() {
				if recover() != nil {
					out = "none"
				}
			}()
			maps.Copy(dst, source)
			var values []int64
			for _, x := range []int64{-1, 0, 1, 2} {
				v, ok := dst[x]
				if !ok {
					v = 99
				}
				values = append(values, v)
			}
			return fmt.Sprintf("(some (%t, %d, %s))", dst != nil, len(dst), literal(values))
		}()
		fmt.Fprintf(&src, "  checkMap %d (table %t 0 %s) (table %t 10 %s) %s\n",
			k, tc.dst != nil, literal(tc.dst), tc.src != nil, literal(tc.src), result)
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
