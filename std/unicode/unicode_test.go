package unicode

import (
	"testing"
	std "unicode"
)

// TestSameAsStd checks that each function of the copy gives the same result
// as the standard library, for each rune from -1 to MaxRune + 1 and for
// some more runes that are not valid. With a Go of another Unicode version
// than the tables (tablesVersion), it checks the runes from -1 to MaxLatin1
// only: they are the same in each version, and the others can differ.
func TestSameAsStd(t *testing.T) {
	last := rune(MaxRune + 1)
	if std.Version != tablesVersion {
		t.Logf("the tables are of Unicode %s, this Go has Unicode %s: only Latin-1 is checked", tablesVersion, std.Version)
		last = MaxLatin1
	}
	check := func(r rune) {
		if IsLetter(r) != std.IsLetter(r) || IsDigit(r) != std.IsDigit(r) ||
			IsNumber(r) != std.IsNumber(r) || IsSpace(r) != std.IsSpace(r) ||
			IsUpper(r) != std.IsUpper(r) || IsLower(r) != std.IsLower(r) ||
			IsPrint(r) != std.IsPrint(r) || IsGraphic(r) != std.IsGraphic(r) ||
			IsControl(r) != std.IsControl(r) || IsMark(r) != std.IsMark(r) ||
			IsPunct(r) != std.IsPunct(r) || IsSymbol(r) != std.IsSymbol(r) ||
			IsTitle(r) != std.IsTitle(r) {
			t.Fatalf("a predicate of %#x", r)
		}
		if ToUpper(r) != std.ToUpper(r) || ToLower(r) != std.ToLower(r) || ToTitle(r) != std.ToTitle(r) {
			t.Fatalf("ToUpper, ToLower or ToTitle of %#x", r)
		}
		for c := -1; c <= MaxCase; c++ {
			if To(c, r) != std.To(c, r) {
				t.Fatalf("To(%d, %#x)", c, r)
			}
		}
	}
	for r := rune(-1); r <= last; r++ {
		check(r)
	}
	for _, r := range []rune{-1 << 31, -0x10000, -256, -0xFF, 0x110100, 0x7fffffff, 1<<31 - 0xFF} {
		check(r)
	}
}
