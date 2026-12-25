// Package origin has errors that say why the values of a print are not known,
// and calls with no model that give one error (issue #1048).
package origin

import (
	"context"
	"fmt"
	"os/exec"

	"example.com/fmtcross/deporigin"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type Str struct{ X int }

func (Str) String() string { N++; return "str" }

func wait(ctx context.Context) error { return ctx.Err() }

// The message names the call of ctx.Err in wait.
//
//lean:ensures true
func Helper(ctx context.Context) string {
	err := wait(ctx)
	return fmt.Sprintf("failed: %v", err)
}

//lean:ensures true
func Command(name string) string {
	_, err := exec.Command(name).Output()
	return fmt.Sprintf("failed: %v", err)
}

// The value is a parameter: there is no other place to name.
//
//lean:ensures true
func Param(err error) string { return fmt.Sprint(err) }

// Each of these gives one error, that the callee has no model.
//
//lean:ensures true
func LeftOut() { deporigin.Send(Str{1}) }

//lean:ensures true
func Interface(r deporigin.Runner) { r.Run(Str{1}) }

//lean:ensures true
func Receiver(b deporigin.Box) { b.Send() }

// This one has a model, so the String method is the error.
//
//lean:ensures true
func Kept() int { return deporigin.Kept(Str{1}) }

// In a trusted body, a call with no model is no error: the String method is.
//
//lean:trusted
//lean:ensures true
func TrustedLeftOut() bool { deporigin.Send(Str{1}); return true }

//lean:trusted
//lean:ensures true
func TrustedInterface() bool { var r deporigin.Runner; return r == nil || r.Run(Str{1}) != nil }

// After a trusted function, a call with no model is the error again.
//
//lean:ensures true
func AfterTrusted() { deporigin.Send(Str{1}) }
