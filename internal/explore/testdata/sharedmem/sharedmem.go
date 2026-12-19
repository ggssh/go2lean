// Package sharedmem has small programs with shared memory, for the tests
// of the data race check. The name of each program says what the search
// must find.
package sharedmem

import (
	"sync"
	"sync/atomic"
)

func add(p *int, mu *sync.Mutex, wg *sync.WaitGroup) {
	defer wg.Done()
	mu.Lock()
	*p += 1
	mu.Unlock()
}

// PointerOK: two goroutines write through a pointer, each with the lock.
//
//lean:system
//lean:always 0 <= n && n <= 2
func PointerOK() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	n := 0
	wg.Add(2)
	go add(&n, &mu, &wg)
	go add(&n, &mu, &wg)
	wg.Wait()
	if n != 2 {
		panic("an update is lost")
	}
}

func addNoLock(p *int, wg *sync.WaitGroup) {
	defer wg.Done()
	*p += 1
}

// PointerRace: the same with no lock.
//
//lean:system
func PointerRace() {
	var wg sync.WaitGroup
	n := 0
	wg.Add(2)
	go addNoLock(&n, &wg)
	go addNoLock(&n, &wg)
	wg.Wait()
}

// LiteralOK: a function literal changes a variable of the function, and
// the function reads it after the receive.
//
//lean:system
func LiteralOK() {
	done := make(chan bool)
	n := 0
	go func() {
		n = 5
		done <- true
	}()
	<-done
	if n != 5 {
		panic("n is not 5")
	}
}

// LiteralRace: the function reads the variable before the receive.
//
//lean:system
func LiteralRace() {
	done := make(chan bool)
	n := 0
	go func() {
		n = 5
		done <- true
	}()
	if n == 5 {
		n = 6
	}
	<-done
}

// ReadsOK: two goroutines read a variable, and no goroutine writes it then.
//
//lean:system
func ReadsOK() {
	var wg sync.WaitGroup
	n := 1
	p := &n
	out := make(chan int, 2)
	wg.Add(2)
	go func() {
		defer wg.Done()
		out <- *p
	}()
	go func() {
		defer wg.Done()
		out <- *p
	}()
	wg.Wait()
}

// ByValueOK: each literal has the loop variable of its iteration.
//
//lean:system
func ByValueOK() {
	out := make(chan int, 3)
	for i := 0; i < 3; i++ {
		go func() {
			out <- i
		}()
	}
	sum := 0
	for range 3 {
		v := <-out
		sum += v
	}
	if sum != 3 {
		panic("the sum is not 0+1+2")
	}
}

// AtomicOK: two goroutines add to an atomic.Int64.
//
//lean:system
//lean:always n.Load() <= 2
func AtomicOK() {
	var n atomic.Int64
	var wg sync.WaitGroup
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			n.Add(1)
		}()
	}
	wg.Wait()
	if n.Load() != 2 {
		panic("an update is lost")
	}
}

// AtomicFuncOK: the same with the functions of sync/atomic.
//
//lean:system
func AtomicFuncOK() {
	var n int64
	var wg sync.WaitGroup
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			atomic.AddInt64(&n, 1)
		}()
	}
	wg.Wait()
	if atomic.LoadInt64(&n) != 2 {
		panic("an update is lost")
	}
}

// AtomicMixedRace: one goroutine adds with sync/atomic, and the other with n++.
//
//lean:system
func AtomicMixedRace() {
	var n int64
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		atomic.AddInt64(&n, 1)
	}()
	go func() {
		defer wg.Done()
		n++
	}()
	wg.Wait()
}

// AtomicLostPanic: a Load and then a Store is no data race, but an update
// can be lost.
//
//lean:system
func AtomicLostPanic() {
	var n atomic.Int64
	var wg sync.WaitGroup
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			v := n.Load()
			n.Store(v + 1)
		}()
	}
	wg.Wait()
	if n.Load() != 2 {
		panic("an update is lost")
	}
}

// CasOK: a compare-and-swap loop loses no update.
//
//lean:system
func CasOK() {
	var n atomic.Int32
	var wg sync.WaitGroup
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				v := n.Load()
				if n.CompareAndSwap(v, v+1) {
					break
				}
			}
		}()
	}
	wg.Wait()
	if n.Load() != 2 {
		panic("an update is lost")
	}
}

// NilPanic: a write through a nil pointer.
//
//lean:system
func NilPanic() {
	ch := make(chan int, 1)
	var p *int
	ch <- 1
	*p = 1
}

type pair struct {
	a, b inner
	ch   chan int
	wg   sync.WaitGroup
}

type inner struct {
	mu sync.Mutex
	v  int
}

func (p *pair) setB(v int) {
	defer p.wg.Done()
	p.b.mu.Lock()
	p.b.v = v
	p.b.mu.Unlock()
	p.ch <- v
}

// StructOK: a struct with structs, a channel and a WaitGroup as fields. One
// goroutine writes the field a.v and the other the field b.v.
//
//lean:system
//lean:always p.a.v + p.b.v <= 7
func StructOK() {
	p := &pair{ch: make(chan int, 1), a: inner{v: 3}}
	q := p
	p.wg.Add(1)
	go q.setB(4)
	p.a.mu.Lock()
	p.a.v = 3
	p.a.mu.Unlock()
	p.wg.Wait()
	got := <-p.ch
	if got+p.a.v != 7 || p.b.v != 4 {
		panic("wrong values")
	}
}

// StructRace: both goroutines write the field b.v, with different locks.
//
//lean:system
func StructRace() {
	var p pair
	p.ch = make(chan int, 1)
	p.wg.Add(1)
	go p.setB(4)
	p.a.mu.Lock()
	p.b.v = 3
	p.a.mu.Unlock()
	p.wg.Wait()
}

// SelectOK: a select receives into a variable that a literal reads later.
//
//lean:system
func SelectOK() {
	ch := make(chan int, 1)
	done := make(chan bool)
	x := 0
	ch <- 7
	select {
	case x = <-ch:
	}
	go func() {
		if x != 7 {
			panic("x is not 7")
		}
		done <- true
	}()
	<-done
}

// ExitRace: main ends, and two goroutines that it does not wait for write
// the same variable.
//
//lean:system
func ExitRace() {
	start := make(chan bool)
	n := 0
	for range 2 {
		go func() {
			<-start
			n++
		}()
	}
	start <- true
	start <- true
	start <- true
}
