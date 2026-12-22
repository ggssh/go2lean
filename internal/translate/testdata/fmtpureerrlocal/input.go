package fmtpureerrlocal

import "fmt"

// An Error method that prints an error field, but of a local that holds the
// receiver, not of the receiver: that is the receiver again, and the
// recursion does not end (issue #769), so the print is rejected.
type L struct{ Err error }

func (e L) Error() string {
	o := L{Err: e}
	return fmt.Sprint(o.Err)
}

//lean:ensures true
func PrintL(e L) { fmt.Println(e) }
