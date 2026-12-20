// Package axiomstatus has proofs that reach a havoc and an assumption of the
// library: the axiom check lists them (issue #558).
package axiomstatus

import (
	"bytes"
	"os"
)

// Fill writes a buffer: bytes.Buffer.WriteString is an assumption (the size
// stays under the bound of the model).
//
//lean:ensures result == 2
func Fill() int {
	var b bytes.Buffer
	b.WriteString("ab")
	return b.Len()
}

// Cwd reads the working directory: os.Getwd is a havoc (an input).
//
//lean:ensures result >= 0
func Cwd() int {
	d, _ := os.Getwd()
	return len(d)
}
