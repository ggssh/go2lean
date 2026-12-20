// Package hexvalues observes both the written prefix and the untouched tail.
package hexvalues

import (
	"encoding/hex"
	"errors"
)

//lean:ensures true
func Lengths(n int) (int, int, int, int, int) {
	return hex.EncodedLen(n), hex.DecodedLen(n), hex.DecodedLen(-3),
		hex.EncodedLen(1 << 62), hex.EncodedLen(-1 << 63)
}

//lean:ensures true
func Encode(src []byte) (string, int, []byte) {
	dst := make([]byte, 2*len(src)+2)
	dst[len(dst)-2] = 0xfe
	dst[len(dst)-1] = 0xdc
	n := hex.Encode(dst, src)
	return hex.EncodeToString(src), n, dst
}

//lean:ensures true
func Decode(s string) (int, []byte, []byte, bool, string, string) {
	// Include mixed-case pairs before the generated input, even for failures.
	t := "aB00Ff" + s
	dst := make([]byte, len(t)/2+2)
	for i := range dst {
		dst[i] = 0x55
	}
	n, err := hex.Decode(dst, []byte(t))
	b, e := hex.DecodeString(t)
	m, msg := "", ""
	if err != nil {
		m = err.Error()
	}
	if e != nil {
		msg = e.Error()
	}
	return n, dst, b, errors.Is(err, hex.ErrLength), m, msg
}

//lean:ensures true
func Last(c byte) ([]byte, bool, string) {
	// An invalid final byte must take priority over ErrLength.
	s := []byte{'a', '0', c}
	b, err := hex.DecodeString(string(s))
	if err != nil {
		return b, errors.Is(err, hex.ErrLength), err.Error()
	}
	return b, false, ""
}

//lean:ensures true
func EarlyStop(c byte) (int, string) {
	// The first bad digit ends decoding before the next output write.
	src := []byte{'f', 'E', 'b', c, '!', '0'}
	dst := make([]byte, 1)
	n, err := hex.Decode(dst, src)
	if err != nil {
		return n, err.Error()
	}
	return n, ""
}

//lean:ensures true
func ShortEncode(c byte) int {
	dst := make([]byte, 1)
	return hex.Encode(dst, []byte{c})
}

// FailureOrder checks that an invalid high digit wins over another invalid
// digit, and a valid pair attempts a write even if the next digit is bad.
//
//lean:ensures true
func FailureOrder(valid bool) (int, string) {
	dst := make([]byte, 0)
	src := []byte{0xff, '!', '?'}
	if valid {
		src[0] = 'A'
		src[1] = 'a'
	}
	n, err := hex.Decode(dst, src)
	if err != nil {
		return n, err.Error()
	}
	return n, ""
}

// LastDigit compares a valid half-pair with invalid final bytes whose
// messages use the Latin-1 printable and nonprintable branches of %#U.
//
//lean:ensures true
func LastDigit(s string) (string, string, string, bool) {
	prefix := hex.EncodeToString([]byte(s))
	_, odd := hex.DecodeString(prefix + "a")
	_, printErr := hex.DecodeString(prefix + "\xff")
	_, control := hex.DecodeString(prefix + "\xad")
	return odd.Error(), printErr.Error(), control.Error(), errors.Is(odd, hex.ErrLength)
}
