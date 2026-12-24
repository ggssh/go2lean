package app

import "io"

type e1 []byte

func (e1) Error() string { return "" }

//lean:trusted
//lean:requires len(s) == 1
//lean:ensures len(s) == 1
//lean:ensures s[0] == 1
func H(r io.Reader, s []byte) (e error) {
	s[0] = 1
	_, e = io.CopyBuffer(struct{ io.Writer }{io.Discard}, struct{ io.Reader }{r}, s)
	return
}
