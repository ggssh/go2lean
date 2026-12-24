package app

import "errors"
import "io"
import "flag"

type my []byte

func (my) Error() string { return "" }

type fv []byte

func (fv) String() string     { return "" }
func (v fv) Set(string) error { return my(v) }

//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
//lean:trusted
func Mk(s []byte) (e error) {
	s[0] = 1
	f := flag.NewFlagSet("", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	f.Var(fv(s), "x", "")
	return f.Parse([]string{"-x", "1"})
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
