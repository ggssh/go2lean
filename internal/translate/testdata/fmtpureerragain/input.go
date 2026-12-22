package fmtpureerragain

import "fmt"

// An Error method that makes a new error of its own type and prints it: the
// recursion does not go down the error that the receiver wraps, and it does
// not end (issue #769), so the print is rejected. (fmtpureok has the
// wrapped errors that are accepted.)
type Again struct{ N int }

func (e Again) Error() string {
	var err error = Again{N: e.N}
	return err.Error()
}

//lean:ensures true
func PrintAgain(e Again) { fmt.Println(e) }
