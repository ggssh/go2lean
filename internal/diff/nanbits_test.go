package diff

import (
	"path/filepath"
	"slices"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestNaNBits(t *testing.T) {
	t.Parallel()
	const cases = 3
	r, err := Run(filepath.Join("testdata", "nanbits"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"Payload64()": "nanBits64",
		"Payload32()": "nanBits32",
		"SameSign()":  "nanBits64",
		"SameCopy()":  "nanBits64",
		"Computed()":  "nanBits64",
	}
	if len(r.Mismatches)+len(r.Failed)+len(r.Skipped) != 0 || r.Calls != (len(want)+1)*cases {
		t.Fatalf("want exact ordinary observations and unknown NaN observations, got %+v", r)
	}
	seen := map[string]int{}
	for _, u := range r.Unknown {
		// Static reachability can mark a call as unknown even when it
		// takes the exact branch. Compare all its ordinary results here.
		if u.Call == "Ordinary()" {
			if u.Go != u.Lean {
				t.Errorf("ordinary observations differed: %+v", u)
			}
			continue
		}
		if !slices.Contains(u.Placeholders, want[u.Call]) {
			t.Errorf("wrong NaN placeholder: %+v", u)
		}
		if u.Call != "Computed()" && u.Go != "false" {
			t.Errorf("fixture did not distinguish the two Go observations: %+v", u)
		}
		seen[u.Call]++
	}
	for call := range want {
		if seen[call] != cases {
			t.Errorf("%s: got %d unknown observations, want %d", call, seen[call], cases)
		}
	}
}

// A placeholder report alone cannot detect a reused tick. Check the generated
// calls on the same argument twice, the hardest case for false equality.
// The second result must use the next tick, even when both arguments are NaN.
func TestNaNObservationTicks(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("..", "translate", "testdata", "nanobserve"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	checks := `
open ` + res.Namespace + ` Go2Lean.Std

example (x : Float) (k : Nat) (h : x.isNaN = true) : bits64At k x = nanBits64 k := by
  simp [bits64At, h]

example (x : Float32) (k : Nat) (h : x.isNaN = true) : bits32At k x = nanBits32 k := by
  simp [bits32At, h]

example (x s : Float) (k : Nat) (h : s.isNaN = true) :
    copySignAt k x s = Float.ofBits
      ((x.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (nanBits64 k &&& 0x8000000000000000)) := by
  simp only [copySignAt, bits64At, h, ite_true]

example (x : Float) (w : World) :
    (SameBits x x).run w =
      .ok (decide (bits64At w.tick x = bits64At (w.tick + 1) x), { tick := w.tick + 2 }) := rfl

example (x : Float32) (w : World) :
    (SameBits32 x x).run w =
      .ok (decide (bits32At w.tick x = bits32At (w.tick + 1) x), { tick := w.tick + 2 }) := rfl

example (x : Float) (w : World) :
    (SameSign x x).run w =
      .ok (decide (((bits64At w.tick x >>> 63) != 0) = ((bits64At (w.tick + 1) x >>> 63) != 0)),
        { tick := w.tick + 2 }) := rfl

example (x s : Float) (w : World) :
    (WithSign x s).run w =
      .ok ((copySignAt w.tick x s, copySignAt (w.tick + 1) x s), { tick := w.tick + 2 }) := rfl
`
	if out, err := runLeanFile(lean, res.Gen+checks, false); err != nil {
		t.Fatalf("NaN observations did not use consecutive ticks: %v\n%s", err, out)
	}
}
