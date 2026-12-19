// Package shared is a counter that goroutines share, for step 3 of
// docs/design/tla.md: shared memory and data races.
package shared

import "sync"

// counter is a number with a lock.
type counter struct {
	mu sync.Mutex
	n  int
}

// inc adds 1 to the counter, with the lock.
func (c *counter) inc() {
	c.mu.Lock()
	c.n++
	c.mu.Unlock()
}

// Run starts three goroutines that each add 1 to the counter, and waits for
// them. It panics if the counter is not 3 then.
//
// The proofs: no deadlock, no panic and no data race (Run.safe), so the
// counter is 3 at the end in each schedule; every execution ends
// (Run.terminates); and the counter is from 0 to 3 in each state
// (Run.always_1).
//
//lean:system
//lean:terminates
//lean:always 0 <= c.n && c.n <= 3
func Run() {
	c := &counter{}
	var wg sync.WaitGroup
	for i := 0; i < 3; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			c.inc()
		}()
	}
	wg.Wait()
	if c.n != 3 {
		panic("an update is lost")
	}
}
