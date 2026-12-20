package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
	"unicode/utf16"
)

// Cross both surrogate ranges with their neighbors and the full signed
// rune boundaries. A value outside the BMP must not be truncated to uint16.
func TestUTF16DecodeRune(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	runes := []rune{
		-1 << 31, -1, 0, 'A', 0xD7FF, 0xD800, 0xD801, 0xD83D, 0xDBFF,
		0xDC00, 0xDC01, 0xDE00, 0xDFFF, 0xE000, 0xFFFD, 0x1D800, 0x1DC00, 1<<31 - 1,
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Utf16
open Go2Lean Std.WP
set_option experimental.vcgen true

example (a b : Int32) :
    ⦃ True ⦄ Std.utf16DecodeRune a b
    ⦃ fun r => 0 ≤ r.toInt ∧ r.toInt ≤ 0x10FFFF ⦄ := by
  vcgen
  all_goals omega

def main : IO Unit := do
  let runes : List Int32 := [`)
	for i, r := range runes {
		if i > 0 {
			src.WriteString(", ")
		}
		fmt.Fprint(&src, r)
	}
	src.WriteString(`]
  for a in runes do
    for b in runes do
      match Std.utf16DecodeRune a b with
      | .ok r => IO.println r
      | .error _ => throw (IO.userError "unexpected decode error")
`)
	got, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	results := strings.Fields(got)
	if len(results) != len(runes)*len(runes) {
		t.Fatalf("unexpected DecodeRune output: %q", got)
	}
	for i, a := range runes {
		for j, b := range runes {
			want := utf16.DecodeRune(a, b)
			if result := results[i*len(runes)+j]; result != fmt.Sprint(want) {
				t.Errorf("DecodeRune(%#x, %#x): Lean gave %s, Go gave %d", a, b, result, want)
			}
		}
	}
}
