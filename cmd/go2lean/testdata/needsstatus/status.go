// Package needsstatus uses library models of each fidelity: a havoc
// (time.Now, os.Getwd), an assumption (a buffer), and a call that the
// registry has a helper for and the translator does not dispatch to yet
// (os.Getppid and os.Getpagesize have no model; the test gives them rows).
package needsstatus

import (
	"bytes"
	"os"
	"time"
)

// Stamp reads the clock.
func Stamp() int64 {
	return time.Now().Unix()
}

// Where reads the working directory.
func Where() int {
	d, _ := os.Getwd()
	return len(d)
}

// Fill writes a buffer.
func Fill() int {
	var b bytes.Buffer
	b.WriteString("ab")
	return b.Len()
}

// Parent wants a call with no model that the registry lists as a helper with
// no dispatch yet.
func Parent() int {
	return os.Getppid()
}

// Page wants a call with no model that the registry rejects.
func Page() int {
	return os.Getpagesize()
}
