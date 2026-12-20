package translate

import (
	"strings"
	"testing"
)

// TestLeanName checks the one rule of issue #364: a Go name is written as it
// is if Lean reads it as one identifier, and in «» otherwise, and no two Go
// names get one Lean name.
func TestLeanName(t *testing.T) {
	for in, want := range map[string]string{
		"x": "x", "matches": "«matches»", "using": "«using»", "extends": "«extends»",
		"at": "«at»", "exists": "«exists»", "Type": "«Type»", "Prop": "«Prop»",
		"go_spec": "«go_spec»", "matches_1": "matches_1", "matches_": "matches_",
		"Matches": "Matches", "sorry": "«sorry»", "unsafe": "«unsafe»",
		"π": "π", "αβ": "αβ", "ℕ": "ℕ", "λ": "«λ»", "λx": "«λx»", "xλ": "«xλ»",
		"Σ": "«Σ»", "Π": "«Π»", "héllo": "«héllo»", "日本": "«日本»", "_x": "_x",
		"x'": "x'", "matches'": "matches'",
	} {
		if got := leanName(in); got != want {
			t.Errorf("leanName(%q) = %s, want %s", in, got, want)
		}
	}
}

// TestLeanNameInjective checks that leanName never gives two Go names one
// Lean name: «x» is the Lean name x, so the names that leanName leaves as
// they are must not be a name that it writes in «».
func TestLeanNameInjective(t *testing.T) {
	var names []string
	names = append(names, LeanTokenWords...)
	for _, w := range LeanTokenWords {
		names = append(names, w+"_1", w+"_", "_"+w, strings.ToUpper(w), w+"x")
	}
	names = append(names, "x", "x_1", "π", "λ", "λ_1", "héllo", "hello", "日本")
	seen := map[string]string{}
	for _, n := range names {
		l := leanName(n)
		// The Lean name, with the «» that are not needed taken off.
		id := strings.TrimSuffix(strings.TrimPrefix(l, "«"), "»")
		if prev, ok := seen[id]; ok && prev != n {
			t.Errorf("the Go names %q and %q are both the Lean name %s", prev, n, l)
		}
		seen[id] = n
		if l != n && plainLeanIdent(n) && !leanKeywords[n] {
			t.Errorf("leanName(%q) = %s: a plain name is not written in «»", n, l)
		}
	}
}
