// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package url contains the byte escaping and percent-decoding helpers from Go 1.27.4
// (https://go.dev/src/net/url/url.go) and its encoding_table.go.
// The functions have contracts and unhex is named unhexByte to keep
// the translation distinct from the hand-written Lean model.
package url

//lean:ensures result == (('0' <= c && c <= '9') || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F'))
func ishex(c byte) bool {
	return table[c]&hexChar != 0
}

//lean:requires ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
//lean:ensures result < 16
//lean:ensures c <= '9' ==> result == c - '0'
//lean:ensures 'A' <= c && c <= 'F' ==> result == c - 'A' + 10
//lean:ensures 'a' <= c ==> result == c - 'a' + 10
func unhexByte(c byte) byte {
	return 9*(c>>6) + (c & 15)
}

// shouldEscapeByte is Go's shouldEscape with the two modes used by
// QueryEscape and PathEscape. QueryEscape writes a space as +.
//
//lean:requires mode == encodeQueryComponent || mode == encodePathSegment
//lean:ensures result == !(('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z') || ('0' <= c && c <= '9') || c == '-' || c == '_' || c == '.' || c == '~' || (mode == encodePathSegment && (c == '$' || c == '&' || c == '+' || c == ':' || c == '=' || c == '@')))
func shouldEscapeByte(c byte, mode encoding) bool {
	return table[c]&mode == 0
}

const upperhex = "0123456789ABCDEF"

// escapeByte is the output switch of Go 1.27.4 net/url/url.go:232-248,
// returning its one or three bytes instead of writing into the output buffer.
//
//lean:requires mode == encodeQueryComponent || mode == encodePathSegment
//lean:ensures len(result) == 1 || len(result) == 3
func escapeByte(c byte, mode encoding) string {
	switch {
	case c == ' ' && mode == encodeQueryComponent:
		return "+"
	case shouldEscapeByte(c, mode):
		return string([]byte{'%', upperhex[c>>4], upperhex[c&15]})
	default:
		return string([]byte{c})
	}
}

// escapeString uses the output pass of Go's escape, without its allocation
// fast paths. The upper bound leaves room for a percent triplet per byte.
//
//lean:requires mode == encodeQueryComponent || mode == encodePathSegment
//lean:requires len(s) <= 3074457345618258602
//lean:ensures len(s) <= len(result) && len(result) <= 3 * len(s)
func escapeString(s string, mode encoding) string {
	out := ""
	//lean:invariant 0 <= i && i <= len(s)
	//lean:invariant i <= len(out) && len(out) <= 3 * i
	//lean:decreases len(s) - i
	for i := 0; i < len(s); i++ {
		out += escapeByte(s[i], mode)
	}
	return out
}
