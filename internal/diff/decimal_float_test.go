package diff

import (
	"fmt"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestDecimalFloat compares the error only. In particular, 2^53+1 rounds
// and the largest 20-digit integer exceeds MaxUint64, but neither fails.
func TestDecimalFloat(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Float
open Go2Lean

example (s : GoString) (lo : 1 ≤ s.size) (hi : s.size ≤ 20)
    (digits : ∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    Std.strconvParseFloat s 64 = .ok (parseFloatValue s 64, none) :=
  Std.strconvParseFloat_decimal s lo hi digits

`)
	for _, s := range []string{
		"0", "9", "00000000000000000000", "00000000000000000001",
		"1234567890", "9007199254740993", "18446744073709551615",
		"18446744073709551616", "99999999999999999999",
	} {
		if _, err := strconv.ParseFloat(s, 64); err != nil {
			t.Fatalf("ParseFloat(%q, 64): %v", s, err)
		}
		fmt.Fprintf(&src, "example : let s := %s; Std.strconvParseFloat s 64 = .ok (parseFloatValue s 64, none) := rfl\n",
			stringValue(s).leanLit)
	}
	// Outside the special case, preserve the old opaque result whether Go
	// succeeds or reports an error. The compiled stand-in always returns nil,
	// so check the expression in Lean instead of executing the stand-in.
	for _, tc := range []struct {
		s    string
		bits int
	}{
		{"", 64}, {"123456789012345678901", 64}, {"-1", 64}, {"+1", 64},
		{"1.0", 64}, {"1e2", 64}, {" 1", 64}, {"1/", 64}, {"1:", 64},
		{"1\xff", 64}, {"1\x00", 64}, {"١", 64}, {"123", 32}, {"123", 0},
	} {
		fmt.Fprintf(&src, "example : let s := %s; Std.strconvParseFloat s %[2]d = .ok (parseFloatValue s %[2]d, parseFloatError s %[2]d) := rfl\n",
			stringValue(tc.s).leanLit, tc.bits)
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("strconv.ParseFloat: %v\n%s", err, out)
	}
}
