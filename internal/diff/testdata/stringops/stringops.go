// Package stringops checks string models on inputs with known structure.
package stringops

import (
	"bytes"
	"strings"
)

// Cuts exercises overlapping separators, zero and negative limits, and
// insertion at rune boundaries. The final byte is malformed UTF-8.
//
//lean:ensures true
func Cuts(s, repl string, n int8) ([]string, []string, string, string, int, int) {
	t := "aaa" + s + "é\xff"
	return strings.SplitN(t, "aa", int(n)), strings.SplitN(t, "", int(n)),
		strings.Replace(t, "aa", repl, int(n)), strings.ReplaceAll(t, "", repl),
		strings.Count(t, "aa"), strings.Count(t, "")
}

// Edges uses Unicode whitespace and a cutset that includes the replacement
// rune. A malformed byte decodes to that rune too.
//
//lean:ensures true
func Edges(s string, n uint8) (string, string, string, []string, string) {
	t := "\xff　" + s + "\t\u00a0�"
	cutset := "　\t\u00a0�"
	return strings.Trim(t, cutset), strings.TrimLeft(t, cutset), strings.TrimRight(t, cutset),
		strings.Fields(t), strings.Repeat(s, int(n%5))
}

// Repair distinguishes adjacent malformed bytes from a valid U+FFFD
// encoding. There must be one replacement per malformed run.
//
//lean:ensures true
func Repair(s, repl string) (string, string) {
	t := "\xff\xfe�\xc0" + s + "\x80"
	return strings.ToValidUTF8(t, repl), string(bytes.ToValidUTF8([]byte(t), []byte(repl)))
}
