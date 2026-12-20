// Package copybuiltin has the builtin copy (issue #449, and the pool of
// google/uuid, #489): copy(dst, src) gives the count and the new dst, which
// the caller takes back as for any call that writes a slice.
package copybuiltin

// CopyArr copies into a local array.
//
//lean:requires len(src) <= 8
//lean:ensures result == len(src)
func CopyArr(src []byte) int {
	var a [8]byte
	n := copy(a[:], src)
	return n + int(a[0])*0
}

// CopyPart copies to the tail of a local array.
//
//lean:ensures result >= 0
func CopyPart(src []byte) int {
	var a [8]byte
	copy(a[2:], src)
	return int(a[2]) + int(a[7]) + int(a[0])
}

// Fill writes a parameter: the caller gets the new value.
func Fill(dst []int, src []int) int {
	n := copy(dst, src)
	return n*100 + len(dst)
}

// CopyStr copies a string into a byte slice.
func CopyStr(s string) int {
	b := make([]byte, 4)
	n := copy(b, s)
	return n*1000 + int(b[0]) + int(b[3])
}

// Shift copies a slice onto a part of itself: the result is the one of
// memmove, because the model reads the source as a value.
func Shift(xs []int) int {
	return copy(xs[1:], xs)
}

// S has a slice that a pointer parameter reaches.
type S struct{ xs []int }

// Field writes the slice of a struct behind a pointer parameter.
func Field(s *S, src []int) int {
	return copy(s.xs, src)
}
