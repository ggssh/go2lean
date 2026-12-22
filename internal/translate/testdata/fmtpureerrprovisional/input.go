package fmtpureerrprovisional

import "fmt"

// X prints the error that it wraps, which can be a Y, which prints the error
// that it wraps, which can be an X: that recursion goes down the error and
// ends. But X also writes a variable, so it is not pure, and neither is Y,
// which can call it (issue #769): Y is decided while X is, and its result
// then must not be kept as pure.
var hits int

type X struct{ Err error }

func (x X) Error() string {
	s := fmt.Sprint(x.Err)
	hits++
	return s
}

type Y struct{ Err error }

func (y Y) Error() string { return fmt.Sprint(y.Err) }

//lean:ensures true
func PrintX(x X) { fmt.Println(x) }

//lean:ensures true
func PrintY(y Y) { fmt.Println(y) }
