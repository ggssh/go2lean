// Copyright 2009 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

// Package url contains the percent-decoding helpers from Go 1.27.4
// (https://go.dev/src/net/url/url.go) and its encoding_table.go.
// The functions have contracts and unhex is named unhexByte to keep
// the translation distinct from the hand-written Lean model.
// The factors of the product in unhex are reversed so Lean infers byte.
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
	return (c>>6)*9 + (c & 15)
}
