package syssharedreject

import "sync"

// The forms of shared memory that a concurrent program cannot have.

type node struct {
	mu   sync.Mutex
	n    int
	name string
}

func (c node) get() int { return 0 }

func byValue(c node) {}

func worker() {}

// Main has one of each.
//
//lean:system
func Main() {
	var c node
	d := c
	var p *node
	c.name = "x"
	c.get()
	byValue(c)
	nodes := make(chan *node)
	for i := 0; i < 3; i++ {
		go func() {
			i++
		}()
	}
	ch := make(chan int)
	ch = nil
	go func() {
		ch <- 1
	}()
	var q *node = nil
	_, _, _, _ = d, p, nodes, q
	go worker()
}
