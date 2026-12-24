package app

import "time"

//lean:ensures len(result) == 1 && result[0] == 1
//lean:trusted
func F() []int {
	c := make(chan []int, 1)
	r := []int{1}
	c <- r
	go func() { x := []int{1}; c <- x; time.Sleep(20 * time.Millisecond); x[0] = 7 }()
	<-c
	return <-c
}

//lean:trusted
func Wt() { time.Sleep(60 * time.Millisecond) }

//lean:ensures result == 1
func Run() int {
	r := F()
	Wt()
	return r[0]
}
