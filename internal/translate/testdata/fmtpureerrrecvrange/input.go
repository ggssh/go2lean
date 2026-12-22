package fmtpureerrrecvrange

import "fmt"

// The receiver is assigned by a range with =: e.Err is then the receiver
// itself, and the recursion does not end (issue #769). (//lean:trusted: the
// translator does not translate the method, only the fmt guard sees it.)
type E struct{ Err error }

//lean:trusted
func (e E) Error() string {
	for _, e = range []E{{Err: e}} {
	}
	return fmt.Sprintf("x %v", e.Err)
}

//lean:ensures result == 1
func F() int {
	fmt.Println(E{})
	return 1
}
