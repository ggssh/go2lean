// Package defers has the deferred calls that a branch registers, and those
// of a pointer that the function assigns after the defer. The end of the name
// says what Go does, and what the search must find.
package defers

import (
	"sync"
	"sync/atomic"
)

func doneIf(wg *sync.WaitGroup, b bool) {
	if b {
		defer wg.Done()
	}
}

func lockIf(mu *sync.Mutex, b bool) {
	if b {
		mu.Lock()
		defer mu.Unlock()
	}
}

func closeIf(ch chan int) {
	select {
	case <-ch:
		defer close(ch)
	default:
	}
}

// The model ran the deferred Done of the branch that did not run.
//
//lean:system
func DoneDeadlock() {
	var wg sync.WaitGroup
	wg.Add(1)
	doneIf(&wg, false)
	wg.Wait()
}

//lean:system
func CloseDeadlock() {
	ch := make(chan int, 1)
	closeIf(ch)
	<-ch
}

//lean:system
func BranchesOK() {
	var wg sync.WaitGroup
	mu := sync.Mutex{}
	wg.Add(1)
	doneIf(&wg, true)
	wg.Wait()
	lockIf(&mu, false)
	lockIf(&mu, true)
	mu.Lock()
	mu.Unlock()
}

func doneOfFirst(p, q *sync.WaitGroup) {
	defer p.Done()
	p = q
	p.Wait()
}

type locks struct {
	wg sync.WaitGroup
	mu sync.Mutex
	n  atomic.Int64
}

func fieldsOfFirst(p, q *locks) {
	p.mu.Lock()
	defer p.mu.Unlock()
	defer (&p.wg).Done()
	defer (&(*p).n).Add(1)
	p = q
	p.mu.Lock()
}

func addToFirst(p, q *atomic.Int64) {
	defer p.Add(1)
	p = q
	p.Add(5)
}

// The receiver is the one at the defer.
//
//lean:system
func ReceiverOK() {
	var a, b sync.WaitGroup
	a.Add(1)
	doneOfFirst(&a, &b)
	a.Wait()
	c := locks{}
	e := locks{}
	c.wg.Add(1)
	fieldsOfFirst(&c, &e)
	c.wg.Wait()
	c.mu.Lock()
	e.mu.Unlock()
	if c.n.Load() != 1 {
		panic("the wrong field")
	}
	var m, n atomic.Int64
	addToFirst(&m, &n)
	if m.Load() != 1 || n.Load() != 5 {
		panic("the wrong receiver")
	}
}
