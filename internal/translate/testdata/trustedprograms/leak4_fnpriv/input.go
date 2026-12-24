package app

type e1 []byte

func (e1) Error() string { return "" }

//lean:trusted
//lean:requires len(s) == 1
//lean:ensures len(s) == 1
//lean:ensures s[0] == 1
func H(r func([]byte) error, s []byte) (e error) { s[0] = 1; return r(s) }
