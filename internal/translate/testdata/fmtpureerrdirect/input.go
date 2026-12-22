package fmtpureerrdirect

import "fmt"

// A cycle whose last call goes down an error field, but whose first call
// does not: GA calls Error of a new GB that holds GA, and GB prints its
// field, which is that GA again. Each call of the cycle must go down the
// error (issue #769); this one does not end, so the prints are rejected.
type GA struct{ Err error }
type GB struct{ Err error }

func (a GA) Error() string { return GB{Err: a}.Error() }
func (b GB) Error() string { return fmt.Sprintf("%v", b.Err) }

//lean:ensures true
func PrintGA(a GA) { fmt.Println(a) }
