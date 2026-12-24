// Package depexit makes an error of the library with memory in it (issue #912).
package depexit

import "os/exec"

func New(b []byte) bool { var err error = &exec.ExitError{Stderr: b}; return err != nil }
