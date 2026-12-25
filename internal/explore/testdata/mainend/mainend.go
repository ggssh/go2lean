// Package mainend has programs where a goroutine runs after the last
// operation of the //lean:system function. In Go it can run before the
// program ends, so it can panic, or have a data race.
package mainend

import "sync"

//lean:system
func WaitGroupPanic() {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		wg.Wait()
		panic("after the last operation of main")
	}()
	wg.Done()
}

//lean:system
func ClosePanic() {
	ch, d := make(chan int), make(chan int)
	go func() {
		<-ch
		close(d)
		close(d)
	}()
	ch <- 1
}

//lean:system
func WriteRace() {
	x := 0
	ch := make(chan int)
	go func() { <-ch; x++ }()
	go func() { <-ch; x++ }()
	close(ch)
}

// A goroutine that waits forever does not stop the program.
//
//lean:system
func BlockedOK() {
	ch := make(chan int)
	go func() { <-ch; <-ch }()
	ch <- 1
}

// A goroutine that runs forever does not stop the program.
//
//lean:system
func SpinOK() {
	ch, stop := make(chan int, 1), make(chan int)
	go func() {
		for {
			select {
			case <-stop:
				return
			case ch <- 1:
			default:
			}
		}
	}()
	<-ch
}
