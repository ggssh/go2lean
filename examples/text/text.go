// Package text calls the string functions of the standard library that
// go2lean has models of (lean/Go2Lean/Strings.lean). The differential test
// runs these functions in Go and in Lean, so it compares each model with Go.
package text

import (
	"fmt"
	"strconv"
	"strings"
)

// Join3 gives a + sep + b.
//
//lean:requires len(a) + len(sep) + len(b) < 1000000000000
//lean:ensures len(result) == len(a) + len(sep) + len(b)
func Join3(a, sep, b string) string {
	return a + sep + b
}

// Split is strings.Split.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(sep) > 0 ==> len(result) >= 1
func Split(s, sep string) []string {
	return strings.Split(s, sep)
}

// Port reads a decimal number from 0 to 65535.
//
//lean:ensures (err == nil) == (0 <= decimal(s) && decimal(s) <= 65535)
//lean:ensures err == nil ==> int(n) == decimal(s)
func Port(s string) (n uint16, err error) {
	v, err := strconv.ParseUint(s, 10, 16)
	return uint16(v), err
}

// Hex64 reads a hexadecimal number of 64 bits.
//
//lean:ensures result1 != nil || result1 == nil
func Hex64(s string) (uint64, error) {
	return strconv.ParseUint(s, 16, 64)
}

// Bin is strconv.ParseUint with base 2 and the bit size of int.
//
//lean:ensures result1 != nil || result1 == nil
func Bin(s string) (uint64, error) {
	return strconv.ParseUint(s, 2, 0)
}

// Base36 is strconv.ParseUint with base 36 and 8 bits.
//
//lean:ensures result1 != nil || result1 == nil
func Base36(s string) (uint64, error) {
	return strconv.ParseUint(s, 36, 8)
}

// BadBitSize is strconv.ParseUint with a bit size that is not valid: it
// always gives an error.
//
//lean:ensures result1 != nil
func BadBitSize(s string) (uint64, error) {
	return strconv.ParseUint(s, 10, 65)
}

// Errorf gives an error that is not nil.
//
//lean:ensures result != nil
func Errorf(s string, n int) error {
	return fmt.Errorf("bad %q at %d", s, n)
}

// HasPrefix is strings.HasPrefix.
//
//lean:ensures result ==> len(prefix) <= len(s)
func HasPrefix(s, prefix string) bool {
	return strings.HasPrefix(s, prefix)
}

// Index is strings.Index.
//
//lean:ensures result >= -1
//lean:ensures result >= 0 ==> result+len(sub) <= len(s)
func Index(s, sub string) int {
	return strings.Index(s, sub)
}

// Cut is strings.Cut.
//
//lean:ensures found ==> len(before)+len(sep)+len(after) == len(s)
//lean:ensures !found ==> before == s && after == ""
func Cut(s, sep string) (before, after string, found bool) {
	return strings.Cut(s, sep)
}

// Contains is strings.Contains.
//
//lean:ensures result == (strings.Index(s, sub) >= 0)
//lean:ensures result ==> len(sub) <= len(s)
func Contains(s, sub string) bool {
	return strings.Contains(s, sub)
}

// HasSuffix is strings.HasSuffix.
//
//lean:ensures result ==> len(suffix) <= len(s)
func HasSuffix(s, suffix string) bool {
	return strings.HasSuffix(s, suffix)
}

// TrimPrefix is strings.TrimPrefix.
//
//lean:ensures strings.HasPrefix(s, prefix) ==> len(prefix)+len(result) == len(s)
//lean:ensures !strings.HasPrefix(s, prefix) ==> result == s
func TrimPrefix(s, prefix string) string {
	return strings.TrimPrefix(s, prefix)
}

// TrimSuffix is strings.TrimSuffix.
//
//lean:ensures strings.HasSuffix(s, suffix) ==> len(result)+len(suffix) == len(s)
//lean:ensures !strings.HasSuffix(s, suffix) ==> result == s
func TrimSuffix(s, suffix string) string {
	return strings.TrimSuffix(s, suffix)
}

// TrimSpace is strings.TrimSpace.
//
//lean:ensures len(result) <= len(s)
//lean:ensures !strings.HasPrefix(result, " ") && !strings.HasSuffix(result, " ")
//lean:ensures result == strings.TrimSpace(s)
func TrimSpace(s string) string {
	return strings.TrimSpace(s)
}

// Join2 is strings.Join of two strings.
//
//lean:requires len(a) < 1000000000000 && len(b) < 1000000000000 && len(sep) < 1000000000000
//lean:ensures len(result) == len(a) + len(sep) + len(b)
func Join2(a, b, sep string) string {
	return strings.Join([]string{a, b}, sep)
}

// ToLower is strings.ToLower.
//
//lean:requires len(s) <= 1152921504606846976
//lean:ensures s == "" ==> result == ""
//lean:ensures s == "HTTPS" ==> result == "https"
//lean:ensures result == strings.ToLower(s)
func ToLower(s string) string {
	return strings.ToLower(s)
}

// ParseInt8 is strconv.ParseInt with base 10 and 8 bits.
//
//lean:ensures (result1 == nil) == ((0 <= decimal(s) && decimal(s) <= 127) || (strings.HasPrefix(s, "+") && 0 <= decimal(strings.TrimPrefix(s, "+")) && decimal(strings.TrimPrefix(s, "+")) <= 127) || (strings.HasPrefix(s, "-") && 0 <= decimal(strings.TrimPrefix(s, "-")) && decimal(strings.TrimPrefix(s, "-")) <= 128))
//lean:ensures result1 == nil && strings.HasPrefix(s, "-") ==> int(result0) == -decimal(strings.TrimPrefix(s, "-"))
//lean:ensures result1 == nil && !strings.HasPrefix(s, "-") ==> int(result0) == decimal(strings.TrimPrefix(s, "+"))
//lean:ensures -128 <= result0 && result0 <= 127
func ParseInt8(s string) (int64, error) {
	return strconv.ParseInt(s, 10, 8)
}

// ParseInt1 is strconv.ParseInt with a bit size of 1. Go gives -1 and a
// nil error for "-5": the range check of ParseUint gives 1, which is in the
// range of ParseInt. The differential test compares the model with this.
//
//lean:ensures result1 != nil || result1 == nil
func ParseInt1(s string) (int64, error) {
	return strconv.ParseInt(s, 10, 1)
}

// ParseHex is strconv.ParseInt with base 16 and the bit size of int.
//
//lean:ensures result1 != nil || result1 == nil
func ParseHex(s string) (int64, error) {
	return strconv.ParseInt(s, 16, 0)
}

// Atoi is strconv.Atoi.
//
//lean:ensures 0 <= decimal(s) && decimal(s) <= 9223372036854775807 ==> result1 == nil && result0 == decimal(s)
//lean:ensures result1 == nil && strings.HasPrefix(s, "-") ==> int(result0) == -decimal(strings.TrimPrefix(s, "-"))
//lean:ensures result1 == nil && !strings.HasPrefix(s, "-") ==> int(result0) == decimal(strings.TrimPrefix(s, "+"))
func Atoi(s string) (int, error) {
	return strconv.Atoi(s)
}

// Itoa is strconv.Itoa.
//
//lean:ensures n >= 0 ==> decimal(result) == n
//lean:ensures n < 0 ==> strings.HasPrefix(result, "-") && decimal(strings.TrimPrefix(result, "-")) == -n
func Itoa(n int) string {
	return strconv.Itoa(n)
}

// RoundTrip is strconv.Atoi of strconv.Itoa.
//
//lean:ensures result0 == n && result1 == nil
func RoundTrip(n int) (int, error) {
	return strconv.Atoi(strconv.Itoa(n))
}

// Sprintf is fmt.Sprintf. The model knows the text (issue #125): s, "=",
// the digits of n, " (", "true" or "false" and ")". The bound counts 21
// bytes for n, 5 for b and the 10 bytes of the format.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= len(s) + 36
func Sprintf(s string, n int, b bool) string {
	return fmt.Sprintf("%s=%d (%v)", s, n, b)
}

// Sprint is fmt.Sprint. The model knows the text: Go puts a space between
// two arguments when neither is a string, so here there is no space.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= len(s) + 45
func Sprint(n int, s string, u uint8) string {
	return fmt.Sprint(n, s, u)
}

// Format prints integers of each width, a bool and a string with %d, %v,
// %s, %t and %%. The differential test checks each byte of the text.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= 2*len(s) + 230
func Format(a int8, b int16, c int32, d int64, e uint8, f uint16, g uint32, h uint64, t bool, s string) string {
	return fmt.Sprintf("%d %v|%d,%v;%d %d%v %v %t%%%s %v", a, b, c, d, e, f, g, h, t, s, s)
}

// FormatOther has verbs that the model does not know (%q, %x and a width):
// the text is opaque, and Go gives the same text for the same arguments.
//
//lean:ensures len(result) >= 0
func FormatOther(n int, s string) string {
	return fmt.Sprintf("%q %x %5d", s, n, n)
}

// SprintAll is fmt.Sprint of each kind: Go puts a space between two
// arguments when neither is a string.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= 3*len(s) + 120
func SprintAll(a int8, e uint64, t bool, s string) string {
	return fmt.Sprint(a, e, t, s, a, s, s, t)
}

// Wrap gives an error that wraps the error of strconv.Atoi.
//
//lean:ensures (result == nil) == (0 <= decimal(s) && decimal(s) <= 9223372036854775807 || strings.HasPrefix(s, "-") && 0 <= decimal(strings.TrimPrefix(s, "-")) && decimal(strings.TrimPrefix(s, "-"))-1 <= 9223372036854775807 || strings.HasPrefix(s, "+") && 0 <= decimal(strings.TrimPrefix(s, "+")) && decimal(strings.TrimPrefix(s, "+")) <= 9223372036854775807)
func Wrap(s string) error {
	_, err := strconv.Atoi(s)
	if err != nil {
		return fmt.Errorf("bad number %q: %w", s, err)
	}
	return nil
}
