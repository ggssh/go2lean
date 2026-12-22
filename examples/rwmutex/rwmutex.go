// Package rwmutex verifies a shared value protected by a reader/writer lock.
package rwmutex

import "sync"

//lean:system
func Run() {
	var state shared
	var done sync.WaitGroup
	done.Add(3)
	go read(&state, &done)
	go write(&state, &done)
	go read(&state, &done)
	done.Wait()
}

type shared struct {
	mu    sync.RWMutex
	value int
}

func read(s *shared, done *sync.WaitGroup) {
	defer done.Done()
	s.mu.RLock()
	defer s.mu.RUnlock()
	first := s.value
	if s.value != first {
		panic("the value changed while read-locked")
	}
}

func write(s *shared, done *sync.WaitGroup) {
	defer done.Done()
	s.mu.Lock()
	s.value = 1
	s.mu.Unlock()
}
