package sysalwaysreject

import "sync"

var total = 0

// Each //lean:always here is an error: a condition is over the integers,
// the booleans and the channels of the top level of the function body.
//
//lean:system
//lean:always n +
//lean:always n + 1
//lean:always inner > 0
//lean:always total == 0
//lean:always ch == ch
//lean:always wg == wg
//lean:always count() == 0
//lean:always n / 2 == 0
func Run() {
	n := 0
	var wg sync.WaitGroup
	ch := make(chan int, 1)
	for i := 0; i < 1; i++ {
		inner := i
		ch <- inner
	}
	wg.Wait()
	n = <-ch
	_ = n
}

func count() int { return 0 }

// F is not a //lean:system function.
//
//lean:always true
func F() {}
