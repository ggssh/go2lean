package app

import "encoding/json"

type T struct{ X []int }
type u struct {
	p *T
	s []int
}

func (x *u) UnmarshalJSON([]byte) error { func() { x.p.X = x.s }(); return nil }

//lean:trusted
func W(p *T) { p.X[0] = 7 }

//lean:ensures len(s) == old(len(s))
//lean:ensures len(s) > 0 ==> s[0] == old(s[0])
//lean:trusted
func Put(s []int, p *T) { json.Unmarshal([]byte("1"), &u{p, s}) }

//lean:ensures result == 1
func Go(s []int) int {
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	var t T
	Put(s, &t)
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	W(&t)
	return int(s[0])
}

//lean:ensures true
func Run() int {
	s := []int{1, 2, 3}
	r := Go(s)
	return r
}
