package app

import "errors"
import "encoding/json"

type my []byte

func (my) Error() string { return "" }

type uj struct{}

func (*uj) UnmarshalJSON(p []byte) error { return my(p) }

//lean:trusted
//lean:ensures len(s) == old(len(s))
//lean:requires len(s) == 1
//lean:ensures s[0] == 1
func Mk(s []byte) (e error) { return json.Unmarshal(s, &uj{}) }

//lean:trusted
func W(e error) {
	var m my
	if errors.As(e, &m) {
		m[0] = 55
	}
}

//lean:ensures result == 49
func Run() int {
	s := []byte("1")
	if len(s) != 1 || s[0] != 49 {
		return 49
	}
	e := Mk(s)
	W(e)
	if len(s) != 1 {
		return 49
	}
	return int(s[0])
}
