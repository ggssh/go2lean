package translate

import (
	"math/rand"
	"regexp/syntax"
	"strings"
	"testing"
)

// regexpHeight is the height of the tree, as calcHeight in regexp/syntax.
func regexpHeight(re *syntax.Regexp) int {
	h := 1
	for _, sub := range re.Sub {
		h = max(h, 1+regexpHeight(sub))
	}
	return h
}

// TestRegexpHeight checks the claim of Re.maxLen (lean/Go2Lean/Regexp.lean):
// the height of the tree of Go is at most the length of the pattern. Go
// gives an error for a tree of height more than 1000, and the model does not
// compute the height: it gives an error for a pattern of more than 1000 bytes.
// So if a pattern of at most 1000 bytes had a tree of height more than 1000,
// the model would compile it and Go would not.
func TestRegexpHeight(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	// Pieces that add levels to the tree: groups, repetitions, alternatives,
	// and common prefixes that Go factors out of alternatives.
	pieces := []string{"a", "b", "(", ")", "|", "*", "+", "?", "{2}", "{0,3}", "[ab]", "(?:", "ab", "a(", "|a", `\d`, "(|", "a|a", "ab|", "^", `\b`}
	worst := -1 << 30
	for i := 0; i < 300000; i++ {
		var b strings.Builder
		for j := r.Intn(48); j >= 0; j-- {
			b.WriteString(pieces[r.Intn(len(pieces))])
		}
		p := b.String()
		re, err := syntax.Parse(p, syntax.Perl)
		if err != nil {
			continue
		}
		if d := regexpHeight(re) - len(p); d > worst {
			worst = d
		}
		if regexpHeight(re) > len(p) {
			t.Fatalf("%q: height %d, length %d", p, regexpHeight(re), len(p))
		}
	}
	// Nested groups, and alternatives with long common prefixes.
	for n := 1; n < 300; n += 7 {
		for _, p := range []string{
			strings.Repeat("(", n) + "a" + strings.Repeat(")", n),
			strings.Repeat("(|a", n) + strings.Repeat(")*", n),
			strings.Repeat("(?:a*", n) + strings.Repeat(")*", n),
			strings.Repeat("a", n) + "b|" + strings.Repeat("a", n) + "c|" + strings.Repeat("a", n-1) + "d",
		} {
			re, err := syntax.Parse(p, syntax.Perl)
			if err != nil {
				continue
			}
			if regexpHeight(re) > len(p) {
				t.Fatalf("%q: height %d, length %d", p, regexpHeight(re), len(p))
			}
		}
	}
	t.Logf("the largest height minus length: %d", worst)
}

// TestRegexpSubset checks the patterns that the translator rejects.
func TestRegexpSubset(t *testing.T) {
	for p, want := range map[string]string{
		`a\12b`:                   "",
		`\0`:                      "",
		`(?P<n>a)|(?P<n>b)`:       "",
		`\x41`:                    "",
		`[\x61-\x{7A}]`:           "",
		`\x{1F600}`:               "",
		`(?i)a`:                   "(?i",
		strings.Repeat("a", 1000): "",
		strings.Repeat("a", 1001): regexpTooLong,
		`(a{100}){100}`:           "", // Go gives an error, and the model too
		strings.Repeat("(", 1001): "",
		`[[:alpha:]]`:             "", // the 14 POSIX ASCII classes are modelled (issue #545)
		`[[:^digit:]a[:xdigit:]]`: "",
		`[[:nope:]]`:              "", // Go gives an error, and the model too
		`(?i)[[:alpha:]]`:         "(?i",
		`\pL[[:alpha:]]`:          `\p`,
	} {
		if got := regexpSubsetError(p); got != want {
			t.Errorf("%.20q: %q, want %q", p, got, want)
		}
	}
}
