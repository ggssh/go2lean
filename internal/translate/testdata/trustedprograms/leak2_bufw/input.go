package app

import "errors"
import "bufio"

type my []byte

func (my) Error() string { return "" }

type wb struct{}

func (wb) Write(p []byte) (int, error) { return 0, my(p) }

//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
//lean:trusted
func Mk(s []byte) (e error) {
	s[0] = 1
	x := bufio.NewWriterSize(wb{}, 16)
	y := append(s, make([]byte, 0)...)
	_ = y
	_, e = x.Write(s)
	return x.Flush()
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
	s := []byte{1}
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
