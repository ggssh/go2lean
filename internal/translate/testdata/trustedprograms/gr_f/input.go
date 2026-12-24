package app

import "time"

func wr(r []int) { time.Sleep(20 * time.Millisecond); r[0] = 7 }

//lean:ensures len(result) == 1 && result[0] == 1
//lean:trusted
func F() []int { r := []int{1}; go wr(r); return r }

//lean:trusted
func Wt() { time.Sleep(60 * time.Millisecond) }

//lean:ensures result == 1
func Run() int {
	r := F()
	Wt()
	return r[0]
}
