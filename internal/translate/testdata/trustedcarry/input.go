// Package trustedcarry has //lean:trusted functions that give the memory of a
// parameter back in a value whose model has no memory: another trusted
// function could write the parameter through it, so each one is an error
// (issue #909).
package trustedcarry

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
)

type my []int

func (my) Error() string { return "" }

//lean:trusted
func Err(s []int) error { return my(s) }

//lean:trusted
func Wrapped(s []int) error { return fmt.Errorf("%w", my(s)) }

//lean:trusted
func Deferred(s []int) (e error) { defer func() { e.(my)[0] = 2 }(); return my(s) }

type box struct{ E error }

//lean:trusted
func Struct(s []int) box { return box{my(s)} }

//lean:trusted
func Param(b *box, s []int) { b.E = my(s) }

//lean:trusted
func Writer(s []byte) io.Writer { return bytes.NewBuffer(s[:0]) }

//lean:trusted
func Func(s []int) func() { return func() { s[0] = 2 } }

type ptr struct{ X int }

func (*ptr) Error() string { return "" }

//lean:trusted
func Pointer(p *ptr) error { return p }

//lean:trusted
func Any(x any) error { return x.(error) }

// These are fine: the error has no memory of the parameter.

//lean:trusted
func Fresh(s []int) error { return errors.New(fmt.Sprint(s)) }

//lean:trusted
func Save(b []byte) error { return os.WriteFile("f", b, 0o600) }

//lean:trusted
func Same(e error) error { return fmt.Errorf("a: %w", e) }
