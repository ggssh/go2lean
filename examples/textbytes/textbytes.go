// Package textbytes calls the bytes functions that go2lean has models of
// (lean/Go2Lean/Bytes.lean, issue #43). The differential test runs these
// functions in Go and in Lean, so it compares each model with Go.
//
// In Go, the results of bytes.TrimSpace, TrimPrefix, TrimSuffix, Trim,
// TrimLeft, TrimRight, Split, Fields, Cut, CutPrefix, CutSuffix, SplitN,
// TrimFunc, TrimLeftFunc, TrimRightFunc and FieldsFunc share memory with the argument. The
// model gives a copy, so these functions only read the results, and return a
// length, a string or a bool.
package textbytes

import (
	"bytes"
	"strings"
)

// Equal is bytes.Equal.
//
//lean:ensures result == bytes.Equal(b, a)
//lean:ensures result ==> len(a) == len(b)
func Equal(a, b []byte) bool {
	return bytes.Equal(a, b)
}

// Compare is bytes.Compare.
//
//lean:ensures -1 <= result && result <= 1
//lean:ensures result == -bytes.Compare(b, a)
//lean:ensures result == 0 ==> bytes.Equal(a, b)
//lean:ensures bytes.Equal(a, b) ==> result == 0
func Compare(a, b []byte) int {
	return bytes.Compare(a, b)
}

// SameText tells if two byte slices have the same bytes, with
// bytes.Compare.
//
//lean:ensures result == bytes.Equal(a, b)
func SameText(a, b []byte) bool {
	return bytes.Compare(a, b) == 0
}

// HasPrefix is bytes.HasPrefix.
//
//lean:ensures result ==> len(prefix) <= len(s)
//lean:ensures result == bytes.HasPrefix(s, prefix)
func HasPrefix(s, prefix []byte) bool {
	return bytes.HasPrefix(s, prefix)
}

// HasSuffix is bytes.HasSuffix.
//
//lean:ensures result ==> len(suffix) <= len(s)
func HasSuffix(s, suffix []byte) bool {
	return bytes.HasSuffix(s, suffix)
}

// Contains is bytes.Contains.
//
//lean:ensures result ==> len(sub) <= len(s)
//lean:ensures result == (bytes.Index(s, sub) >= 0)
func Contains(s, sub []byte) bool {
	return bytes.Contains(s, sub)
}

// Index is bytes.Index.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result+len(sep) <= len(s)
func Index(s, sep []byte) int {
	return bytes.Index(s, sep)
}

// LastIndex is bytes.LastIndex.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result+len(sep) <= len(s)
func LastIndex(s, sep []byte) int {
	return bytes.LastIndex(s, sep)
}

// IndexByte is bytes.IndexByte.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result < len(s) && s[result] == c
func IndexByte(s []byte, c byte) int {
	return bytes.IndexByte(s, c)
}

// Count is bytes.Count.
//
//lean:requires len(s) < 1000000000000
//lean:ensures 0 <= result && result <= len(s)+1
//lean:ensures len(sep) > 0 ==> result <= len(s)
func Count(s, sep []byte) int {
	return bytes.Count(s, sep)
}

// TrimSpaceLen is the length of bytes.TrimSpace.
//
//lean:ensures result <= len(s)
//lean:ensures result == len(bytes.TrimSpace(s))
func TrimSpaceLen(s []byte) int {
	return len(bytes.TrimSpace(s))
}

// TrimSpace is bytes.TrimSpace, as a string: a copy.
//
//lean:ensures len(result) <= len(s)
func TrimSpace(s []byte) string {
	return string(bytes.TrimSpace(s))
}

// TrimPrefixLen is the length of bytes.TrimPrefix.
//
//lean:ensures bytes.HasPrefix(s, prefix) ==> result == len(s)-len(prefix)
//lean:ensures !bytes.HasPrefix(s, prefix) ==> result == len(s)
func TrimPrefixLen(s, prefix []byte) int {
	return len(bytes.TrimPrefix(s, prefix))
}

// TrimSuffixLen is the length of bytes.TrimSuffix.
//
//lean:ensures bytes.HasSuffix(s, suffix) ==> result == len(s)-len(suffix)
//lean:ensures !bytes.HasSuffix(s, suffix) ==> result == len(s)
func TrimSuffixLen(s, suffix []byte) int {
	return len(bytes.TrimSuffix(s, suffix))
}

// TrimSuffix is bytes.TrimSuffix, as a string: a copy.
//
//lean:ensures len(result) <= len(s)
func TrimSuffix(s, suffix []byte) string {
	return string(bytes.TrimSuffix(s, suffix))
}

// Trim is bytes.Trim, as a string: a copy.
//
//lean:ensures len(result) <= len(s)
//lean:ensures cutset == "" ==> len(result) == len(s)
func Trim(s []byte, cutset string) string {
	return string(bytes.Trim(s, cutset))
}

// TrimLeft is bytes.TrimLeft, as a string: a copy.
//
//lean:ensures len(result) <= len(s)
func TrimLeft(s []byte, cutset string) string {
	return string(bytes.TrimLeft(s, cutset))
}

// TrimRight is bytes.TrimRight, as a string: a copy.
//
//lean:ensures len(result) <= len(s)
func TrimRight(s []byte, cutset string) string {
	return string(bytes.TrimRight(s, cutset))
}

// SplitCount is the number of parts of bytes.Split.
//
//lean:requires len(s) < 1000000000000
//lean:ensures result <= len(s)+1
//lean:ensures len(sep) > 0 ==> result >= 1
func SplitCount(s, sep []byte) int {
	return len(bytes.Split(s, sep))
}

// FirstField is the first part of bytes.Split, as a string: a copy.
//
//lean:requires len(s) < 1000000000000 && len(sep) > 0
func FirstField(s, sep []byte) string {
	parts := bytes.Split(s, sep)
	return string(parts[0])
}

// Words is the number of words of s that do not start with '#'.
//
//lean:ensures 0 <= result && result <= len(s)
func Words(s []byte) int {
	fs := bytes.Fields(s)
	n := 0
	//lean:invariant 0 <= n && n <= iterations()
	for _, f := range fs {
		if !bytes.HasPrefix(f, []byte("#")) {
			n++
		}
	}
	return n
}

// Join2 is bytes.Join of two slices. A slice in a slice literal shares
// memory, so the elements are new slices.
//
//lean:requires len(a) < 1000000 && len(b) < 1000000 && len(sep) < 1000000
//lean:ensures len(result) == len(a)+len(sep)+len(b)
func Join2(a, b string, sep []byte) []byte {
	return bytes.Join([][]byte{[]byte(a), []byte(b)}, sep)
}

// Repeat is bytes.Repeat with a small count.
//
//lean:requires len(s) < 1000000
//lean:ensures len(result) == len(s)*int(n)
func Repeat(s []byte, n uint8) []byte {
	return bytes.Repeat(s, int(n))
}

// ToLower is bytes.ToLower, as a string.
//
//lean:requires len(s) <= 1152921504606846976
//lean:ensures len(s) == 0 ==> len(result) == 0
func ToLower(s []byte) string {
	return string(bytes.ToLower(s))
}

// ToUpper is bytes.ToUpper, as a string.
//
//lean:requires len(s) <= 1152921504606846976
//lean:ensures len(s) == 0 ==> len(result) == 0
func ToUpper(s []byte) string {
	return string(bytes.ToUpper(s))
}

// EqualFold is bytes.EqualFold.
//
//lean:ensures result == bytes.EqualFold(t, s)
//lean:ensures bytes.Equal(s, t) ==> result
func EqualFold(s, t []byte) bool {
	return bytes.EqualFold(s, t)
}

// RuneSearch is bytes.IndexRune, bytes.ContainsRune, bytes.IndexAny, bytes.ContainsAny,
// bytes.LastIndexAny and bytes.LastIndexByte.
//
//lean:ensures -1 <= result0 && result0 < len(s) && -1 <= result2 && result2 < len(s)
//lean:ensures -1 <= result4 && result4 < len(s) && -1 <= result5 && result5 < len(s)
func RuneSearch(s []byte, r rune, chars string, c byte) (int, bool, int, bool, int, int) {
	return bytes.IndexRune(s, r), bytes.ContainsRune(s, r), bytes.IndexAny(s, chars),
		bytes.ContainsAny(s, chars), bytes.LastIndexAny(s, chars), bytes.LastIndexByte(s, c)
}

// CutAll is bytes.Cut, bytes.CutPrefix and bytes.CutSuffix, as strings.
func CutAll(s, sep []byte) (string, string, bool, string, bool, string, bool) {
	before, after, found := bytes.Cut(s, sep)
	rest, hasPre := bytes.CutPrefix(s, sep)
	head, hasSuf := bytes.CutSuffix(s, sep)
	return string(before), string(after), found, string(rest), hasPre, string(head), hasSuf
}

// SplitNCount is the number of parts of bytes.SplitN, and the first.
//
//lean:requires len(s) < 1000000
//lean:ensures n == 0 ==> result0 == 0
//lean:ensures result0 <= len(s)+1
func SplitNCount(s, sep []byte, n int8) (int, string) {
	parts := bytes.SplitN(s, sep, int(n))
	if len(parts) == 0 {
		return 0, ""
	}
	return len(parts), string(parts[0])
}

// ReplaceBytes is bytes.Replace and bytes.ReplaceAll, as strings.
//
//lean:requires len(s) < 1000 && len(new) < 1000
//lean:ensures n == 0 ==> len(result0) == len(s)
func ReplaceBytes(s, old, new []byte, n int8) (string, string) {
	return string(bytes.Replace(s, old, new, int(n))), string(bytes.ReplaceAll(s, old, new))
}

// Valid is bytes.ToValidUTF8, as a string.
// Bound the worst case of one replacement for each input byte.
//
//lean:requires len(s) < 2147483648 && len(r) < 2147483648
//lean:ensures len(r) == 0 ==> len(result) <= len(s)
func Valid(s, r []byte) string {
	return string(bytes.ToValidUTF8(s, r))
}

// RuneCount is the length of bytes.Runes.
//
//lean:ensures result <= len(s)
func RuneCount(s []byte) int {
	return len(bytes.Runes(s))
}

// SpaceSearch is bytes.IndexFunc, bytes.LastIndexFunc, bytes.ContainsFunc and
// strings.ContainsFunc with a test for a space.
//
//lean:ensures -1 <= result0 && result0 < len(s) && -1 <= result1 && result1 < len(s)
//lean:ensures result2 == result3
func SpaceSearch(s []byte) (int, int, bool, bool) {
	isSpace := func(r rune) bool { return r == ' ' || r == '\t' }
	return bytes.IndexFunc(s, isSpace), bytes.LastIndexFunc(s, isSpace),
		bytes.ContainsFunc(s, isSpace), strings.ContainsFunc(string(s), isSpace)
}

// TrimSpaces is bytes.TrimFunc, bytes.TrimLeftFunc, bytes.TrimRightFunc and
// bytes.FieldsFunc with a test for a space, as strings.
func TrimSpaces(s []byte) (string, string, string, int) {
	isSpace := func(r rune) bool { return r == ' ' || r == '\t' }
	return string(bytes.TrimFunc(s, isSpace)), string(bytes.TrimLeftFunc(s, isSpace)),
		string(bytes.TrimRightFunc(s, isSpace)), len(bytes.FieldsFunc(s, isSpace))
}

// Shout is bytes.Map with a rune made upper case, as a string.
//
//lean:requires len(s) < 1000000
//lean:ensures len(result) <= 4*len(s)
func Shout(s []byte) string {
	return string(bytes.Map(func(r rune) rune {
		if 'a' <= r && r <= 'z' {
			return r - 'a' + 'A'
		}
		return r
	}, s))
}

// SplitAfterCount is the number of parts of bytes.SplitAfter and
// bytes.SplitAfterN, and the first part, as a string.
//
//lean:requires len(s) < 1000000
//lean:ensures result0 <= len(s)+1 && result1 <= len(s)+1
//lean:ensures n == 0 ==> result1 == 0
func SplitAfterCount(s, sep []byte, n int8) (int, int, string) {
	parts := bytes.SplitAfter(s, sep)
	first := ""
	if len(parts) > 0 {
		first = string(parts[0])
	}
	return len(parts), len(bytes.SplitAfterN(s, sep, int(n))), first
}

// CloneLen is bytes.Clone.
//
//lean:ensures result == len(s)
func CloneLen(s []byte) int {
	c := bytes.Clone(s)
	return len(c)
}
