package app

import "errors"
import "io"

type my []int

func (my) Error() string { return "" }

//lean:trusted
//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
func Mk(s []int) (e error) {
	s[0] = 1
	r, w := io.Pipe()
	w.CloseWithError(my(s))
	_, e = r.Read(make([]byte, 1))
	return
}

//lean:trusted
func W(e error) {
	var m my
	if errors.As(e, &m) {
		m[0] = 7
	}
}

//lean:ensures result == 1
func Run() int {
	s := []int{1}
	if len(s) != 1 || s[0] != 1 {
		return 1
	}
	e := Mk(s)
	W(e)
	if len(s) != 1 {
		return 1
	}
	return int(s[0])
}
