// Package mutexpath has uses of a mutex that are right in Go, on each path.
package mutexpath

import "sync"

var mu sync.Mutex

type C struct {
	mu sync.RWMutex
	n  int
}

func Cases(a int) int {
	mu.Lock()
	switch a {
	case 1:
		mu.Unlock()
	case 2:
		mu.Unlock()
		return 2
	default:
		defer mu.Unlock()
		return 3
	}
	mu.Lock()
	mu.Unlock()
	return a
}

func OneOfTwo(a bool) int {
	mu.Lock()
	if a {
		defer mu.Unlock()
	} else {
		defer mu.Unlock()
	}
	return 1
}

func Condition(a bool) int {
	var mu sync.Mutex
	if a {
		mu.Lock()
	}
	if a {
		mu.Unlock()
	}
	return 1
}

func Reads() int {
	var rw sync.RWMutex
	rw.RLock()
	rw.RLock()
	defer rw.RUnlock()
	defer rw.RUnlock()
	return 1
}

func Fresh(n int) int {
	for range n {
		var mu sync.Mutex
		mu.Lock()
	}
	return n
}

func Shadow() int {
	mu.Lock()
	{
		var mu sync.Mutex
		mu.Lock()
	}
	mu.Unlock()
	return 1
}

func Array() int {
	var a [2]sync.Mutex
	a[0].Lock()
	a[1].Lock()
	defer a[0].Unlock()
	defer a[1].Unlock()
	return 1
}

// The caller can hold read locks too.
func (c *C) Give() {
	c.mu.RUnlock()
	c.mu.RUnlock()
}

func InitIf(k int) int {
	var a sync.Mutex
	if a.Lock(); k > 0 {
		a.Unlock()
		return 1
	}
	a.Unlock()
	return 2
}

func InitSwitch(k int) int {
	var a sync.Mutex
	switch a.Lock(); k {
	case 1:
		a.Unlock()
		return 1
	}
	a.Unlock()
	return 2
}

func InitElse(k int) int {
	var a sync.Mutex
	if k > 5 {
		k--
	} else if a.Lock(); k > 0 {
		a.Unlock()
	} else {
		a.Unlock()
	}
	a.Lock()
	return k
}
