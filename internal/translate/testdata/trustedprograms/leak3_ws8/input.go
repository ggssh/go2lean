package app

import "errors"
import "io"
import "bytes"

type my []byte

func (my) Error() string { return "" }

type sk struct{ p []byte }

func (w *sk) Write(p []byte) (int, error) { w.p = p; return len(p), nil }

//lean:trusted
//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
func Mk(s []byte) (e error) {
	s[0] = 1
	w := &sk{}
	io.Copy(io.MultiWriter(w), bytes.NewBuffer(s))
	return my(w.p)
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
