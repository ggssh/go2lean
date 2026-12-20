// Package stringsplit exercises byte boundaries in strings operations.
package stringsplit

import "strings"

// Check compares both the pieces and the reconstructed bytes.
//
//lean:ensures true
func Check(s, sep string) ([]string, string, string, bool, bool, string, string) {
	parts := strings.Split(s, sep)
	before, after, found := strings.Cut(s, sep)
	return parts, before, after, found, strings.Contains(s, sep),
		strings.Join(parts, sep), strings.TrimSpace(s)
}

// Adjacent and overlapping matches distinguish a leftmost split from a
// last match, and force empty leading, internal, and trailing parts.
//
//lean:ensures true
func Overlap(s string) ([]string, string, string, bool, bool, string, string) {
	return Check("aaaaa"+s+"aa", "aa")
}

// An empty separator splits each malformed byte into a part and keeps
// multibyte whitespace intact. TrimSpace should stop at the malformed byte.
//
//lean:ensures true
func RuneBoundaries(s string) ([]string, string, string, bool, bool, string, string) {
	return Check("\u3000\xff¢"+s+"\xc2\u00a0", "")
}

//lean:ensures true
func Missing(s string) ([]string, string, string, bool, bool, string, string) {
	return Check(s, s+"!")
}
