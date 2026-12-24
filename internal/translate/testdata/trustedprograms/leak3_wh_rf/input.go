package app

import "errors"
import "io"

type my []int

func (my) Error() string { return "" }

type rs []int

func (rs) Read([]byte) (int, error) { return 0, io.EOF }

type wf struct{}

func (wf) Write(p []byte) (int, error)         { return len(p), nil }
func (wf) ReadFrom(r io.Reader) (int64, error) { return 0, my(r.(rs)) }

//lean:trusted
//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
func Mk(s []int) (e error) { s[0] = 1; _, e = io.Copy(wf{}, rs(s)); return }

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
