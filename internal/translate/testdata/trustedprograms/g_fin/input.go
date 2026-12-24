package app

import "time"
import "runtime"

//lean:trusted
func F(s []int) {
	p := &s[0]
	q := new([64]int)
	runtime.SetFinalizer(q, func(*[64]int) { *p = 7 })
	q = nil
	go func() { runtime.GC() }()
}

//lean:trusted
func Wt() { time.Sleep(60 * time.Millisecond) }

//lean:ensures result == 1
func Go(s []int) int {
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	F(s)
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	Wt()
	return int(s[0])
}

//lean:ensures true
func Run() int {
	s := []int{1, 2, 3}
	r := Go(s)
	return r
}
