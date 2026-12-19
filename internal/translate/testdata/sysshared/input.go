package sysshared

import (
	"sync"
	"sync/atomic"
)

// Shared memory in a concurrent program: a variable with &, a variable
// that a function literal changes, a struct with a lock, and atomic values.

type inner struct {
	mu sync.Mutex
	v  int
}

type box struct {
	in    inner
	ch    chan int
	wg    sync.WaitGroup
	total atomic.Int64
}

func (b *box) put(v int) {
	defer b.wg.Done()
	b.in.mu.Lock()
	b.in.v += v
	b.in.mu.Unlock()
	b.total.Add(1)
	b.ch <- v
}

func add(p *int, mu *sync.Mutex, by int) {
	mu.Lock()
	*p += by
	mu.Unlock()
}

// Main uses each form.
//
//lean:system
//lean:always b.in.v <= 4 && n <= 5 && b.total.Load() <= 1
func Main() {
	b := &box{ch: make(chan int, 1), in: inner{v: 0}}
	var mu sync.Mutex
	n := 0
	flag := false
	var hits int32
	done := make(chan bool)
	b.wg.Add(1)
	go b.put(4)
	go func(by int) {
		add(&n, &mu, by)
		flag = true
		atomic.AddInt32(&hits, 1)
		done <- true
	}(3)
	<-done
	b.wg.Wait()
	select {
	case n = <-b.ch:
	}
	n++
	if flag && n == 5 || b.in.v == 4 && atomic.LoadInt32(&hits) == 1 {
		return
	}
	panic("wrong values")
}
