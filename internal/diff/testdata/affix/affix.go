// Package affix compares prefix and suffix operations on strings and byte slices.
package affix

import (
	"bytes"
	"strings"
)

// Check returns the trimmed contents, including any invalid UTF-8.
//
//lean:ensures true
func Check(s, p string) (bool, bool, string, string, bool, bool, string, string) {
	b, a := []byte(s), []byte(p)
	return strings.HasPrefix(s, p), strings.HasSuffix(s, p),
		strings.TrimPrefix(s, p), strings.TrimSuffix(s, p),
		bytes.HasPrefix(b, a), bytes.HasSuffix(b, a),
		string(bytes.TrimPrefix(b, a)), string(bytes.TrimSuffix(b, a))
}

// Match puts the same nonempty sequence at both ends. Independent random
// strings rarely match. Repetition checks that only one copy is removed.
//
//lean:ensures true
func Match(s, p string) (bool, bool, string, string, bool, bool, string, string) {
	a := "\x00" + p + "\xff"
	return Check(a+a+s+a+a, a)
}
