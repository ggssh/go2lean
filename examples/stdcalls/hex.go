package stdcalls

import (
	"encoding/hex"
	"errors"
)

// HexRoundTrip encodes b and decodes the text: no error, and the bytes
// come back, as many as there were.
//
//lean:requires len(b) < 1<<40
//lean:ensures err == nil
//lean:ensures len(result) == len(b)
func HexRoundTrip(b []byte) (result []byte, err error) {
	return hex.DecodeString(hex.EncodeToString(b))
}

// HexText gives the text of b: two digits for each byte.
//
//lean:requires len(b) < 1<<40
//lean:ensures len(result) == 2*len(b)
func HexText(b []byte) string {
	return hex.EncodeToString(b)
}

// HexInto encodes src into a buffer of the right size.
//
//lean:requires len(src) < 1<<40
//lean:ensures len(result) == 2*len(src)
func HexInto(src []byte) []byte {
	dst := make([]byte, hex.EncodedLen(len(src)))
	n := hex.Encode(dst, src)
	return dst[:n]
}

// HexFrom decodes src into a buffer of the right size and gives the bytes
// before the first error.
//
//lean:requires len(src) < 1<<40
func HexFrom(src []byte) ([]byte, error) {
	dst := make([]byte, hex.DecodedLen(len(src)))
	n, err := hex.Decode(dst, src)
	return dst[:n], err
}

// HexOdd tells whether s ends with a digit that has no pair.
func HexOdd(s string) bool {
	_, err := hex.DecodeString(s)
	return errors.Is(err, hex.ErrLength)
}
