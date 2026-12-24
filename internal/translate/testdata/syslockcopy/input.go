// Package syslockcopy has copies of a WaitGroup and a Mutex in a concurrent
// program (a copy is another primitive in Go), and deferred calls that the
// model does not have.
package syslockcopy

import (
	"maps"
	"sync"
	"sync/atomic"
)

func byValue(wg sync.WaitGroup) { wg.Done() }

func muByValue(mu sync.Mutex) { mu.Unlock() }

func named() (wg sync.WaitGroup) { return }

type counter struct {
	mu sync.Mutex
	n  int64
	a  atomic.Int64
}

//lean:system
func Copies() {
	var wg, w2 sync.WaitGroup
	var mu sync.Mutex
	c := counter{}
	wg.Add(1)
	byValue(wg)
	go muByValue(mu)
	named()
	a := wg
	var b = mu
	p := &wg
	d := *p
	e, f := c.mu, 1
	wg = w2
	mu = sync.Mutex{}
	c.mu = sync.Mutex{}
	a.Done()
	b.Unlock()
	d.Done()
	e.Unlock()
	_ = f
}

func loop(wg *sync.WaitGroup, ch chan int) {
	for i := 0; i < 2; i++ {
		defer wg.Done()
	}
	for v := range ch {
		if v == 0 {
			defer close(ch)
		}
	}
}

func moves(c, d *counter) {
	defer atomic.AddInt64(&c.n, 1)
	defer c.a.Add(1)
	c = d
}

func del(m map[int]int) map[int]int {
	r := maps.Clone(m)
	defer delete(r, 1)
	return r
}

//lean:system
func Defers() {
	var wg sync.WaitGroup
	ch := make(chan int)
	loop(&wg, ch)
	c := &counter{}
	d := &counter{}
	moves(c, d)
	r := del(map[int]int{1: 1})
	_ = r
}
