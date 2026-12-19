// Package selects has the rules of select that the model must keep.
package sysselect

// Ready has no panic: the default case runs only if no case can run with
// the channels as they are, and a case that can run is taken.
//
//lean:system
func Ready() {
	ch := make(chan int, 1)
	select {
	case <-ch:
		panic("a value from an empty channel")
	default:
	}
	ch <- 1
	select {
	case v := <-ch:
		if v != 1 {
			panic("the wrong value")
		}
	default:
		panic("the case that can run did not run")
	}
	var none chan int
	select {
	case none <- 1:
		panic("a send on a nil channel")
	case <-none:
		panic("a receive from a nil channel")
	default:
	}
	close(ch)
	select {
	case _, ok := <-ch:
		if ok {
			panic("ok from a closed channel")
		}
	}
}

// DefaultWithPartner can take the default case: the sender may not be at
// its send yet when the select runs.
//
//lean:system
func DefaultWithPartner() {
	ch := make(chan int)
	go send(ch)
	select {
	case <-ch:
	default:
		panic("default")
	}
}

// CaseWithPartner can take the receive: the sender may be at its send.
//
//lean:system
func CaseWithPartner() {
	ch := make(chan int)
	go send(ch)
	select {
	case <-ch:
		panic("case")
	default:
	}
}

// Both is a send case of one select with a receive case of another.
//
//lean:system
func Both() {
	ch := make(chan int)
	quit := make(chan int)
	go offer(ch, quit)
	select {
	case v := <-ch:
		if v == 7 {
			panic("met")
		}
	case <-quit:
	}
}

// Blocked deadlocks: no case of the select can ever run.
//
//lean:system
func Blocked() {
	ch := make(chan int)
	select {
	case <-ch:
	}
}

// SendClosed panics: a send case on a closed channel can run, and it panics.
//
//lean:system
func SendClosed() {
	ch := make(chan int, 1)
	close(ch)
	select {
	case ch <- 1:
	}
}

func send(ch chan<- int) { ch <- 1 }

func offer(ch chan<- int, quit <-chan int) {
	select {
	case ch <- 7:
	case <-quit:
	}
}

// Loop has break and continue in a select: break ends the select, and
// continue goes to the next pass of the loop.
//
//lean:system
func Loop() {
	ch := make(chan int, 3)
	n := 0
	for i := 0; i < 3; i++ {
		select {
		case ch <- i:
			if i == 1 {
				continue
			}
			n++
		default:
			break
		}
		n++
	}
	var v int
	var ok bool
	select {
	case v, ok = <-ch:
	}
	if !ok || v != 0 || n != 4 {
		panic("loop")
	}
}

// Forever waits forever: a select with no case.
//
//lean:system
func Forever() {
	select {}
}
