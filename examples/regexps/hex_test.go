package regexps

import "testing"

func TestHexMatches(t *testing.T) {
	for _, s := range []string{"A", "Z", "é", "😀", "\x00"} {
		if !HexMatches(s) {
			t.Errorf("missing match for %q", s)
		}
	}
	for _, s := range []string{"", "a", "0", "\xff"} {
		if HexMatches(s) {
			t.Errorf("unexpected match for %q", s)
		}
	}
}
