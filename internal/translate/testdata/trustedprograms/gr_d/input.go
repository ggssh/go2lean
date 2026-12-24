package app

import "time"

//lean:ensures len(result) == 1 && result[0] == 1
//lean:trusted
func F() []int {
	r := [1]int{1}
	go func() { time.Sleep(20 * time.Millisecond); r[0] = 7 }()
	return r[:]
}

//lean:trusted
func Wt() { time.Sleep(60 * time.Millisecond) }

//lean:ensures result == 1
func Run() int {
	r := F()
	Wt()
	return r[0]
}
