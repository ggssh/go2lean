package app

import "slices"
import "encoding/json"

type T struct{ X []int }
type u struct {
	p *T
	s []int
}

func (x u) set()         { func() { x.p.X = x.s }() }
func (t *T) Set(x []int) { t.X = slices.Clone(x) }

//lean:ensures len(s) == old(len(s))
//lean:ensures len(s) > 0 ==> s[0] == old(s[0])
//lean:trusted
func Put(s []int, p *T) { json.Unmarshal([]byte("1"), p); _ = s[0] }

//lean:trusted
func W(p *T) { p.X[0] = 7 }

//lean:ensures result == 1
func Go(s []int, p *T) int {
	if p == nil || len(s) == 0 || s[0] != 1 {
		return 1
	}
	Put(s, p)
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	W(p)
	return int(s[0])
}

//lean:ensures true
//lean:trusted
func Run() int {
	s := []int{1, 2, 3}
	return Go(s, &T{})
}
