// Package copies has the builtin copy (issue #449): copy(dst, src) gives the
// number of elements copied, min(len(dst), len(src)), and the new dst, which
// the caller takes back as for any call that writes a slice.
package copies

// Fill copies src into dst and says how many elements it copied.
//
//lean:ensures (len(dst) <= len(src) ==> result == len(dst)) && (len(src) < len(dst) ==> result == len(src))
func Fill(dst, src []int) int {
	return copy(dst, src)
}

// Text copies a string into a byte slice.
//
//lean:ensures result <= 4 && result <= len(s) && (len(s) >= 4 ==> result == 4)
func Text(s string) int {
	b := make([]byte, 4)
	return copy(b, s)
}

// Shift moves the elements of xs one place up, as memmove does; the last one
// is lost.
//
//lean:requires len(xs) >= 1
//lean:ensures result == len(xs) - 1
func Shift(xs []int) int {
	return copy(xs[1:], xs)
}
