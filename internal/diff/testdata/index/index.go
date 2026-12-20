// Package index checks the first and last byte offsets for both strings and slices.
package index

import (
	"bytes"
	"strings"
)

// Search compares all six results, including -1 for a missing match.
//
//lean:ensures true
func Search(s, sep string, c byte) (int, int, int, int, int, int) {
	b, p := []byte(s), []byte(sep)
	return strings.Index(s, sep), strings.LastIndex(s, sep), strings.IndexByte(s, c),
		bytes.Index(b, p), bytes.LastIndex(b, p), bytes.IndexByte(b, c)
}

// Overlap forces two overlapping matches after an invalid UTF-8 byte.
//
//lean:ensures true
func Overlap(s string) (int, int, int, int, int, int) {
	return Search(s+"\xff\x00\x00\x00", "\x00\x00", 0)
}

// Empty matches at both ends, including when s itself is empty.
//
//lean:ensures true
func Empty(s string) (int, int, int, int, int, int) {
	return Search(s, "", 255)
}

// Missing looks for a longer separator and an absent byte.
//
//lean:ensures true
func Missing(p string) (int, int, int, int, int, int) {
	return Search("a\x00b", "a\x00b"+p+"!", 255)
}

// Runes compares byte offsets for the same decoded input in both packages.
//
//lean:ensures true
func Runes(s, chars string, r rune) (int, int, int, int, int, int) {
	b := []byte(s)
	return strings.IndexRune(s, r), strings.IndexAny(s, chars), strings.LastIndexAny(s, chars),
		bytes.IndexRune(b, r), bytes.IndexAny(b, chars), bytes.LastIndexAny(b, chars)
}

// Malformed puts an invalid byte at either end of a string that also has
// a valid encoding of the replacement rune. All three must match U+FFFD.
//
//lean:ensures true
func Malformed(s string) (int, int, int, int, int, int) {
	return Runes("\xff"+s+"\ufffd\x80", "\xfe", '\ufffd')
}

// Multibyte puts matches after a two-byte rune and before a four-byte rune.
//
//lean:ensures true
func Multibyte(s string) (int, int, int, int, int, int) {
	return Runes("é界"+s+"界🌍", "界", '界')
}

// NoRune checks an empty character set and an invalid rune.
//
//lean:ensures true
func NoRune(s string) (int, int, int, int, int, int) {
	return Runes(s, "", -1)
}
