package fmttext

import "fmt"

// Integers of several widths, a bool and a string go to fmt as
// values that the model prints (issue #125).
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= len(s) + 100
func Text(a int8, b uint16, c int32, t bool, s string) string {
	return fmt.Sprintf("%d/%v %d %t %s%%", a, b, c, t, s)
}

// fmt.Sprint puts a space between two arguments when neither is a string.
//
//lean:requires len(s) < 1000000000000
//lean:ensures len(result) <= len(s) + 100
func Spaces(n int, s string, t bool) string {
	return fmt.Sprint(n, t, s, n)
}

// %q of a []byte prints the quoted text of the bytes, as in uuid.ParseBytes.
func QuotedBytes(b []byte) error {
	return fmt.Errorf("invalid UUID %q", b[:9])
}
