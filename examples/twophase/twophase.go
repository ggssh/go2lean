// Package twophase is two-phase commit with shared memory, the exit test of
// step 3 of docs/design/tla.md. It is the protocol of the TLA+ example
// TwoPhase, as a Go program.
package twophase

import "sync"

// The states of a resource manager, and the decisions of the transaction
// manager.
const (
	working = iota
	prepared
	committed
	aborted
)

// store is the state that the goroutines share, with its lock.
type store struct {
	mu       sync.Mutex
	a, b     int  // the states of the two resource managers
	decision int  // working (no decision yet), committed or aborted
	failed   bool // a resource manager cannot prepare
}

// resource is a resource manager. In phase 1 it votes: it prepares, or it
// aborts if there is a failure. In phase 2 it does what the transaction
// manager decided.
func resource(s *store, state *int, voted *sync.WaitGroup, decided chan bool, done *sync.WaitGroup) {
	defer done.Done()
	s.mu.Lock()
	if s.failed {
		*state = aborted
	} else {
		*state = prepared
	}
	s.mu.Unlock()
	voted.Done()

	<-decided
	s.mu.Lock()
	if s.decision == committed {
		*state = committed
	} else {
		*state = aborted
	}
	s.mu.Unlock()
}

// Run is the transaction manager, with two resource managers and a failure
// that can come at each moment. It commits if both resource managers are
// prepared, and aborts if not.
//
// The proofs: no deadlock, no panic and no data race (Run.safe); every
// execution ends (Run.terminates); and in no state is one resource manager
// committed and the other aborted (Run.always_1). The panic at the end says
// more: the two end in the state that the transaction manager decided.
//
//lean:system
//lean:terminates
//lean:always !(s.a == committed && s.b == aborted) && !(s.a == aborted && s.b == committed)
func Run() {
	s := &store{}
	var voted, done sync.WaitGroup
	decided := make(chan bool)
	voted.Add(2)
	done.Add(3)
	go resource(s, &s.a, &voted, decided, &done)
	go resource(s, &s.b, &voted, decided, &done)
	// The environment: a failure, before, between or after the votes.
	go func() {
		defer done.Done()
		s.mu.Lock()
		s.failed = true
		s.mu.Unlock()
	}()

	voted.Wait()
	s.mu.Lock()
	if s.a == prepared && s.b == prepared {
		s.decision = committed
	} else {
		s.decision = aborted
	}
	s.mu.Unlock()
	close(decided)

	done.Wait()
	if s.a != s.decision || s.b != s.decision {
		panic("a resource manager did not do what was decided")
	}
}
