package fmtpureerrrecvassign

import "fmt"

// An Error method that assigns its value receiver before it prints its
// error field: e.Err is then the receiver itself, not an error inside it,
// and the recursion does not end (issue #769), so the print is rejected.
type E struct{ Err error }

func (e E) Error() string {
	e = E{Err: e}
	return fmt.Sprintf("x %v", e.Err)
}

//lean:ensures result == 1
func F() int {
	fmt.Println(E{})
	return 1
}
