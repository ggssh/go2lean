// Package textmore calls the strings and strconv functions of issue #41 that
// go2lean has models of (lean/Go2Lean/StringsMore.lean), and the conversions
// between strings and runes. The differential test runs these functions in
// Go and in Lean, so it compares each model with Go.
package textmore

import (
	"strconv"
	"strings"
)

// SplitN is strings.SplitN.
//
//lean:requires len(s) < 1000000000000
//lean:ensures n == 0 ==> len(result) == 0
//lean:ensures n > 0 && len(sep) > 0 ==> 1 <= len(result) && len(result) <= n
func SplitN(s, sep string, n int) []string {
	return strings.SplitN(s, sep, n)
}

// Replace is strings.Replace.
//
//lean:requires len(s) < 1000000 && len(new) < 1000000
//lean:ensures n == 0 ==> result == s
//lean:ensures old == new ==> result == s
func Replace(s, old, new string, n int) string {
	return strings.Replace(s, old, new, n)
}

// ReplaceAll is strings.ReplaceAll.
//
//lean:requires len(s) < 1000000 && len(new) < 1000000
//lean:ensures result == strings.ReplaceAll(s, old, new)
//lean:ensures old == new ==> result == s
func ReplaceAll(s, old, new string) string {
	return strings.ReplaceAll(s, old, new)
}

// Count is strings.Count.
//
//lean:requires len(s) < 1000000000000
//lean:ensures 0 <= result && result <= len(s)+1
//lean:ensures len(sub) > 0 ==> result <= len(s)
func Count(s, sub string) int {
	return strings.Count(s, sub)
}

// LastIndex is strings.LastIndex.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result+len(sub) <= len(s)
func LastIndex(s, sub string) int {
	return strings.LastIndex(s, sub)
}

// IndexByte is strings.IndexByte.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result < len(s) && s[result] == c
func IndexByte(s string, c byte) int {
	return strings.IndexByte(s, c)
}

// Repeat is strings.Repeat with a small count.
//
//lean:requires len(s) < 1000000
//lean:ensures len(result) == len(s)*int(n)
func Repeat(s string, n uint8) string {
	return strings.Repeat(s, int(n))
}

// RepeatSigned is strings.Repeat with a count that can be negative: Go
// panics then, and so does the model.
//
//lean:requires n >= 0 && len(s) < 1000000
//lean:ensures len(result) == len(s)*int(n)
func RepeatSigned(s string, n int8) string {
	return strings.Repeat(s, int(n))
}

// Fields is strings.Fields.
//
//lean:ensures len(result) <= len(s)
//lean:ensures forall i int :: 0 <= i && i < len(result) ==> len(result[i]) > 0
func Fields(s string) []string {
	return strings.Fields(s)
}

// ToUpper is strings.ToUpper.
//
//lean:requires len(s) <= 1152921504606846976
//lean:ensures s == "" ==> result == ""
//lean:ensures s == "https" ==> result == "HTTPS"
//lean:ensures result == strings.ToUpper(s)
func ToUpper(s string) string {
	return strings.ToUpper(s)
}

// EqualFold is strings.EqualFold.
//
//lean:ensures result == strings.EqualFold(t, s)
//lean:ensures s == t ==> result
//lean:ensures s == "HTTPS" && t == "https" ==> result
func EqualFold(s, t string) bool {
	return strings.EqualFold(s, t)
}

// Trim is strings.Trim.
//
//lean:ensures len(result) <= len(s)
//lean:ensures cutset == "" ==> result == s
func Trim(s, cutset string) string {
	return strings.Trim(s, cutset)
}

// TrimLeft is strings.TrimLeft.
//
//lean:ensures len(result) <= len(s)
//lean:ensures cutset == "" ==> result == s
func TrimLeft(s, cutset string) string {
	return strings.TrimLeft(s, cutset)
}

// TrimRight is strings.TrimRight.
//
//lean:ensures len(result) <= len(s)
//lean:ensures cutset == "" ==> result == s
func TrimRight(s, cutset string) string {
	return strings.TrimRight(s, cutset)
}

// TrimSlashes removes the slashes at the start of a path.
//
//lean:ensures !strings.HasPrefix(result, "/")
//lean:ensures len(result) <= len(s)
func TrimSlashes(s string) string {
	return strings.TrimLeft(s, "/")
}

// FormatInt is strconv.FormatInt with a base from 2 to 36.
//
//lean:requires base >= 2 && base <= 36
//lean:ensures len(result) >= 1
func FormatInt(i int64, base uint8) string {
	return strconv.FormatInt(i, int(base))
}

// FormatIntAnyBase is strconv.FormatInt with any base: Go panics for a base
// that is not from 2 to 36, and so does the model.
//
//lean:may_panic
func FormatIntAnyBase(i int64, base int) string {
	return strconv.FormatInt(i, base)
}

// FormatUint is strconv.FormatUint with base 36.
//
//lean:ensures len(result) >= 1
func FormatUint(u uint64) string {
	return strconv.FormatUint(u, 36)
}

// HexRoundTrip is strconv.ParseInt of strconv.FormatInt in base 16.
//
//lean:ensures result0 == i && result1 == nil
func HexRoundTrip(i int64) (int64, error) {
	return strconv.ParseInt(strconv.FormatInt(i, 16), 16, 64)
}

// BinRoundTrip is strconv.ParseUint of strconv.FormatUint in base 2.
//
//lean:ensures result0 == u && result1 == nil
func BinRoundTrip(u uint64) (uint64, error) {
	return strconv.ParseUint(strconv.FormatUint(u, 2), 2, 64)
}

// ParseBool is strconv.ParseBool.
//
//lean:ensures s == "true" ==> result0 && result1 == nil
//lean:ensures s == "F" ==> !result0 && result1 == nil
//lean:ensures s == "yes" ==> !result0 && result1 != nil
func ParseBool(s string) (bool, error) {
	return strconv.ParseBool(s)
}

// FormatBool is strconv.FormatBool.
//
//lean:ensures b ==> result == "true"
//lean:ensures !b ==> result == "false"
func FormatBool(b bool) string {
	return strconv.FormatBool(b)
}

// BoolRoundTrip is strconv.ParseBool of strconv.FormatBool.
//
//lean:ensures result0 == b && result1 == nil
func BoolRoundTrip(b bool) (bool, error) {
	return strconv.ParseBool(strconv.FormatBool(b))
}

// Quote is strconv.Quote.
//
//lean:ensures result == strconv.Quote(s)
func Quote(s string) string {
	return strconv.Quote(s)
}

// ParseUintAny is strconv.ParseUint with base 0 and 32 bits: a prefix 0x, 0o, 0b or 0
// sets the base, and '_' can be between digits.
//
//lean:ensures !strings.HasPrefix(s, "0") && !strings.Contains(s, "_") ==> ((result1 == nil) == (0 <= decimal(s) && decimal(s) <= 4294967295))
func ParseUintAny(s string) (uint64, error) {
	return strconv.ParseUint(s, 0, 32)
}

// ParseIntAny is strconv.ParseInt with base 0 and 16 bits.
//
//lean:ensures -32768 <= result0 && result0 <= 32767
func ParseIntAny(s string) (int64, error) {
	return strconv.ParseInt(s, 0, 16)
}

// ParseIntBase is strconv.ParseInt with a base that is not a constant. Go
// gives an error for a base that is not 0 or from 2 to 36, and so does the
// model.
//
//lean:ensures base == 1 ==> result1 != nil
func ParseIntBase(s string, base int) (int64, error) {
	return strconv.ParseInt(s, base, 64)
}

// Runes is []rune(s).
//
//lean:ensures len(result) <= len(s)
func Runes(s string) []rune {
	return []rune(s)
}

// FromRunes is string(rs).
//
//lean:requires len(rs) < 1000000000000
//lean:ensures len(result) <= 4*len(rs)
func FromRunes(rs []rune) string {
	return string(rs)
}

// FromRune is string(r).
//
//lean:ensures 1 <= len(result) && len(result) <= 4
func FromRune(r rune) string {
	return string(r)
}

// RunesRoundTrip is string([]rune(s)): each byte that is not valid UTF-8
// becomes U+FFFD.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= 4*len(s)
func RunesRoundTrip(s string) string {
	return string([]rune(s))
}

// Slug is a string in lower case, without white space at the ends, and with
// "-" in place of each space.
//
//lean:requires len(s) < 1000000
func Slug(s string) string {
	return strings.ReplaceAll(strings.ToLower(strings.TrimSpace(s)), " ", "-")
}

// ToValidUTF8 is strings.ToValidUTF8.
// Bound the worst case of one replacement for each input byte.
//
//lean:requires len(s) < 2147483648 && len(repl) < 2147483648
//lean:ensures len(repl) == 0 ==> len(result) <= len(s)
func ToValidUTF8(s, repl string) string {
	return strings.ToValidUTF8(s, repl)
}

// IndexRune is strings.IndexRune.
//
//lean:ensures -1 <= result && result < len(s)
func IndexRune(s string, r rune) int {
	return strings.IndexRune(s, r)
}

// IndexAny is strings.IndexAny, with strings.ContainsAny and strings.ContainsRune.
//
//lean:ensures -1 <= result0 && result0 < len(s)
func IndexAny(s, chars string, r rune) (int, bool, bool) {
	return strings.IndexAny(s, chars), strings.ContainsAny(s, chars), strings.ContainsRune(s, r)
}

// LastIndexAny is strings.LastIndexAny and strings.LastIndexByte.
//
//lean:ensures -1 <= result0 && result0 < len(s) && -1 <= result1 && result1 < len(s)
func LastIndexAny(s, chars string, c byte) (int, int) {
	return strings.LastIndexAny(s, chars), strings.LastIndexByte(s, c)
}

// Compare is strings.Compare, with strings.Clone.
//
//lean:ensures -1 <= result0 && result0 <= 1 && result1 == a
func Compare(a, b string) (int, string) {
	return strings.Compare(a, b), strings.Clone(a)
}

// CutAffixes is strings.CutPrefix and strings.CutSuffix.
//
//lean:ensures true
func CutAffixes(s, prefix, suffix string) (string, bool, string, bool) {
	a, ok1 := strings.CutPrefix(s, prefix)
	b, ok2 := strings.CutSuffix(s, suffix)
	return a, ok1, b, ok2
}

// SplitAfterParts is the number of parts of strings.SplitAfter and
// strings.SplitAfterN, and the first part of strings.SplitAfter.
//
//lean:requires len(s) < 1000000
//lean:ensures result0 <= len(s)+1 && result1 <= len(s)+1
//lean:ensures len(sep) > 0 ==> result0 >= 1
func SplitAfterParts(s, sep string, n int8) (int, int, string) {
	parts := strings.SplitAfter(s, sep)
	first := ""
	if len(parts) > 0 {
		first = parts[0]
	}
	return len(parts), len(strings.SplitAfterN(s, sep, int(n))), first
}

// AppendNumbers is strconv.AppendInt, strconv.AppendUint and
// strconv.AppendBool on a new slice, as a string.
//
//lean:requires base >= 2 && base <= 36
//lean:ensures len(result) >= 6
func AppendNumbers(i int64, u uint64, base uint8, b bool) string {
	buf := []byte("x")
	buf = strconv.AppendInt(buf, i, int(base))
	buf = strconv.AppendUint(buf, u, int(base))
	buf = strconv.AppendBool(buf, b)
	return string(buf)
}

// Unquoted is strconv.Unquote of s in double quotes: an ASCII string with no
// quote (34), backslash (92) or newline (10) is its own value.
//
//lean:requires forall i int :: 0 <= i && i < len(s) ==> s[i] != 34 && s[i] != 92 && s[i] != 10 && s[i] < 128
//lean:requires len(s) < 1000000
//lean:ensures result == s
func Unquoted(s string) string {
	r, err := strconv.Unquote("\"" + s + "\"")
	if err != nil {
		return "?"
	}
	return r
}

// Raw is strconv.Unquote of s in backquotes: a string with no backquote (96)
// or carriage return (13) is its own value.
//
//lean:requires forall i int :: 0 <= i && i < len(s) ==> s[i] != 96 && s[i] != 13
//lean:requires len(s) < 1000000
//lean:ensures result == s
func Raw(s string) string {
	r, err := strconv.Unquote("`" + s + "`")
	if err != nil {
		return "?"
	}
	return r
}

// UnquoteAny is strconv.Unquote of any string.
//
//lean:ensures err != nil ==> len(v) == 0
func UnquoteAny(s string) (v string, err error) {
	return strconv.Unquote(s)
}

// NextChar is strconv.UnquoteChar: a character takes at least one byte.
//
//lean:ensures err == nil ==> len(tail) < len(s)
//lean:ensures err != nil ==> r == 0 && len(tail) == 0
func NextChar(s string, q byte) (r rune, mb bool, tail string, err error) {
	return strconv.UnquoteChar(s, q)
}

// Backquotable is strconv.CanBackquote: if true, each ASCII byte is not a
// backquote (96) or DEL (127), and is printable or a tab (9).
//
//lean:ensures result ==> forall i int :: 0 <= i && i < len(s) && s[i] < 128 ==> s[i] != 96 && s[i] != 127 && (s[i] >= 32 || s[i] == 9)
func Backquotable(s string) bool {
	return strconv.CanBackquote(s)
}

// QuoteChar is strconv.QuoteRune of a printable ASCII rune.
//
//lean:requires r >= 32 && r < 127 && r != 39 && r != 92
//lean:ensures len(result) == 3 && result[0] == 39 && result[2] == 39
func QuoteChar(r rune) string {
	return strconv.QuoteRune(r)
}

// QuoteAll quotes s three ways, and r.
//
//lean:requires len(s) < 1000000
//lean:ensures len(q) >= 2 && len(a) >= 2 && len(g) >= 2 && len(rq) >= 3 && len(rq) <= 12
func QuoteAll(s string, r rune) (q, a, g, rq string) {
	return strconv.QuoteToASCII(s), strconv.QuoteToGraphic(s), strconv.Quote(s), strconv.QuoteRuneToASCII(r)
}

// AppendQuoted is strconv.AppendQuote and strconv.AppendQuoteRune.
//
//lean:requires len(s) < 1000000
//lean:ensures len(result) >= 5
func AppendQuoted(s string, r rune) string {
	var b []byte
	b = strconv.AppendQuote(b, s)
	b = strconv.AppendQuoteRune(b, r)
	return string(b)
}

// Prefix is strconv.QuotedPrefix: the literal at the start of s.
//
//lean:ensures len(p) <= len(s)
//lean:ensures err != nil ==> len(p) == 0
func Prefix(s string) (p string, err error) {
	return strconv.QuotedPrefix(s)
}

// Printable is strconv.IsPrint and strconv.IsGraphic.
//
//lean:ensures r >= 32 && r < 127 ==> p && g
func Printable(r rune) (p, g bool) {
	return strconv.IsPrint(r), strconv.IsGraphic(r)
}

// QuoteASCII is strconv.Quote: printable ASCII with no quote (34) or
// backslash (92) is the text in quotes.
//
//lean:requires forall i int :: 0 <= i && i < len(s) ==> s[i] >= 32 && s[i] < 127 && s[i] != 34 && s[i] != 92
//lean:requires len(s) < 1000000
//lean:ensures len(result) == len(s)+2 && result[0] == 34 && result[len(s)+1] == 34
//lean:ensures forall i int :: 0 <= i && i < len(s) ==> result[i+1] == s[i]
func QuoteASCII(s string) string {
	return strconv.Quote(s)
}
