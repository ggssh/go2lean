// Package bufiosplits probes partial buffers and delimiter boundaries in bufio.
package bufiosplits

import "bufio"

// Line includes an extra CR to distinguish removing one CR from trimming a run.
//
//lean:ensures true
func Line(s string, eof bool) (int, string, bool, int, string, bool) {
	n, x, e := bufio.ScanLines([]byte(s+"\r\r\nignored"), eof)
	m, y, f := bufio.ScanLines([]byte(s+"\r"), eof)
	return n, string(x), e == nil, m, string(y), f == nil
}

// Word tests the leading and trailing byte counts around malformed UTF-8.
//
//lean:ensures true
func Word(s string, eof bool) (int, string, bool, int, string, bool) {
	n, x, e := bufio.ScanWords([]byte("\u0085\u200a\xff"+s+"\u3000tail"), eof)
	m, y, f := bufio.ScanWords([]byte("\t\u00a0"+s+"\xe2\x80"), eof)
	return n, string(x), e == nil, m, string(y), f == nil
}

// Partial tests incomplete prefixes of two-, three-, and four-byte runes.
// At EOF only the first byte of each malformed sequence is consumed.
//
//lean:ensures true
func Partial(eof bool) (int, string, int, string, int, string) {
	n, x, _ := bufio.ScanRunes([]byte("\xc2"), eof)
	m, y, _ := bufio.ScanRunes([]byte("\xe0\xa0"), eof)
	k, z, _ := bufio.ScanRunes([]byte("\xf4\x8f\xbf"), eof)
	return n, string(x), m, string(y), k, string(z)
}

// Invalid prefixes cannot become scalars even if more bytes arrive.
//
//lean:ensures true
func Invalid(eof bool) (int, string, int, string, int, string) {
	n, x, _ := bufio.ScanRunes([]byte("\xed\xa0"), eof)
	m, y, _ := bufio.ScanRunes([]byte("\xe0\x9f"), eof)
	k, z, _ := bufio.ScanRunes([]byte("\xf4\x90"), eof)
	return n, string(x), m, string(y), k, string(z)
}

// ByteAndRune distinguishes the first byte and the first complete encoding.
//
//lean:ensures true
func ByteAndRune(s string, eof bool) (int, string, bool, int, string, bool) {
	data := []byte("\U0010ffff" + s)
	n, x, e := bufio.ScanBytes(data, eof)
	m, y, f := bufio.ScanRunes(data, eof)
	return n, string(x), e == nil, m, string(y), f == nil
}
