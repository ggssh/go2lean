package fmtpureerrrecvany

import "fmt"

// The same through an any: the receiver is assigned the error that wraps
// it, so e.Err is the receiver again (issue #769).
type E struct{ Err error }

func (e E) Error() string {
	var x any = e
	if err, ok := x.(error); ok {
		e = E{Err: err}
	}
	return fmt.Sprintf("x %v", e.Err)
}

//lean:ensures result == 1
func F() int {
	fmt.Println(E{})
	return 1
}
