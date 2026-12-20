package diff

import (
	"path/filepath"
	"testing"
)

// TestBigIntDispatch runs the translated big.Int functions of
// testdata/bigintcalls in Go and in the model (issue #615), with the edge
// values of int64 as operands. They cover what the owned model of
// lean/Go2Lean/BigInt.lean must get right when it is the model of a *big.Int
// that Go mutates in place: the receiver that is also an operand (z.Mul(z, y),
// z.Mul(x, x), n.DivMod(n, b, m)), the Euclidean division with a negative
// divisor, division by zero, nil receivers and operands (including the two
// cases where Go does not dereference: z.Set(z) and x.Cmp(y) with both nil),
// the low bits of Int64 outside the int64 range, copies of a pointer,
// pointers in a struct and in a slice, and the results of a method on a new
// big.Int. A panic is a result: Go and the model must both panic.
func TestBigIntDispatch(t *testing.T) {
	t.Parallel()
	const cases = 40
	rep, err := Run(filepath.Join("testdata", "bigintcalls"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < 40*cases/2 {
		t.Errorf("%d calls: too few functions ran (skipped %v)", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}

// TestUTF16Dispatch runs unicode/utf16.DecodeRune as the translator calls it
// (issue #599): signed runes, both surrogate ranges and their neighbours.
func TestUTF16Dispatch(t *testing.T) {
	t.Parallel()
	const cases = 60
	rep, err := Run(filepath.Join("testdata", "utf16calls"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < 4*cases/2 {
		t.Errorf("%d calls: too few functions ran (skipped %v)", rep.Calls, rep.Skipped)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
