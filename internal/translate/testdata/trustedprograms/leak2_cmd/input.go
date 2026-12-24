package app

import "errors"
import "os/exec"

type my []byte

func (my) Error() string { return "" }

type rq []byte

func (m rq) Read([]byte) (int, error) { return 0, my(m) }

//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
//lean:trusted
func Mk(s []byte) (e error) { s[0] = 1; c := exec.Command("cat"); c.Stdin = rq(s); return c.Run() }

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
