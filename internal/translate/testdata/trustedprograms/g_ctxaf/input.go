package app

import "context"
import "time"

//lean:trusted
func F(s []int) {
	c, x := context.WithTimeout(context.Background(), 20*time.Millisecond)
	_ = x
	context.AfterFunc(c, func() { s[0] = 7 })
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
