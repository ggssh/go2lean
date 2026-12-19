package sysnilreject

import "sync"

// In Go, wg and mu are nil, and a call of their methods panics. A receive
// from the closed channel cc gives a nil channel. The model has no nil
// pointer, and its zero value is the first channel (issue #185).
//
//lean:system
func Run() {
	var wg *sync.WaitGroup
	wg.Add(1)
	var mu *sync.Mutex
	mu.Lock()
	cc := make(chan chan int, 1)
	close(cc)
}
