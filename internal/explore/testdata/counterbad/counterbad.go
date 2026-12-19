// Package counterbad is the counter of examples/counter with no lock: it
// has a data race.
package counterbad

import "sync"

type counter struct {
	n int
}

func (c *counter) inc() {
	c.n++
}

// Run starts two goroutines that each add 1 to the counter.
//
//lean:system
func Run() {
	c := &counter{}
	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			c.inc()
		}()
	}
	wg.Wait()
}
