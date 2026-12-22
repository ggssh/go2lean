package fmtpureerrstring

import "fmt"

// A recursion through an error field that passes through a String method:
// the rule accepts a recursion only from an Error method to the error that
// its receiver wraps, through Error methods alone, so this one is rejected
// (it would end, but the rule does not follow String methods; issue #769).
type SW struct{ Err error }

func (s SW) String() string { return fmt.Sprintf("%v", s.Err) }
func (s SW) Error() string  { return s.String() }

//lean:ensures true
func PrintSW(s SW) { fmt.Println(s) }
