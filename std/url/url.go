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
