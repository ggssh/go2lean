package fmtpureerrgrow

import "fmt"

// A recursion through an error field that also makes a bigger error: GA
// prints a GB that holds GA, and GB prints its field, which is that GA
// again. It does not end (issue #769), so the print is rejected.
type GA struct{ Err error }
type GB struct{ Err error }

func (a GA) Error() string { return fmt.Sprintf("%v", GB{Err: a}) }
func (b GB) Error() string { return fmt.Sprintf("%v", b.Err) }

//lean:ensures true
func PrintGA(a GA) { fmt.Println(a) }
