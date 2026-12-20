// Package strcallbacks checks the strings models with rune predicates.
package strcallbacks

import "strings"

// Replacement distinguishes the byte offsets and widths of a real replacement
// rune and malformed bytes. Trim and FieldsFunc must keep the original bytes.
//
//lean:ensures true
func Replacement(s string) (int, int, string, string, string, []string) {
	p := func(c rune) bool { return c == '\ufffd' }
	return strings.IndexFunc(s, p), strings.LastIndexFunc(s, p),
		strings.TrimLeftFunc(s, p), strings.TrimRightFunc(s, p), strings.TrimFunc(s, p),
		strings.FieldsFunc(s, p)
}

// Mixed includes adjacent separators and a four-byte rune at a trim boundary.
//
//lean:ensures true
func Mixed(s string) (int, int, string, string, string, []string) {
	return Replacement("\xff\ufffdé\x80\xff" + s + "🌍\ufffd\xfe")
}

// Mapped drops a rune and produces a surrogate and a rune above MaxRune.
// The other output runes include invalid bytes decoded as RuneError.
//
//lean:ensures true
func Mapped(s string) string {
	return strings.Map(func(c rune) rune {
		if c == '-' {
			return -1
		}
		if c == 'x' {
			return 0xd800
		}
		if c == 'y' {
			return 0x110000
		}
		return c
	}, "-xy\xff"+s)
}
