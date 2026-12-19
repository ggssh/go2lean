// Package sysvalues has the values of a concurrent program: strings,
// structs, arrays, slices and maps.
package sysvalues

import (
	"slices"
	"sync"
)

type entry struct {
	term int
	cmd  string
}

type store struct {
	mu    sync.Mutex
	data  map[string]int
	order []string
}

func (s *store) put(k string, v int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if _, ok := s.data[k]; !ok {
		s.order = append(s.order, k)
	}
	s.data[k] = v
}

func last(log []entry) entry {
	return log[len(log)-1]
}

//lean:system
//lean:always len(s.order) <= 1 && state != "failed"
//lean:always forall i < len(log) :: log[i].term == 1 && (forall j < i :: log[j].cmd != "")
func Run() {
	s := &store{data: map[string]int{}}
	state := "follower"
	var log []entry
	var grid [2][2]int
	var wg sync.WaitGroup
	results := make(chan []entry, 2)
	for i := range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			s.put("k", i)
			results <- []entry{{term: 1, cmd: "set"}}
		}()
	}
	wg.Wait()
	for range 2 {
		got := <-results
		log = append(log, got[0])
	}
	grid[1][0] = len(log)
	grid[1][0]++
	copied := slices.Clone(log)
	copied[0].term = 2
	e := last(log)
	if e.term == 1 && grid[1][0] == 3 {
		state = "leader"
	}
	delete(s.data, "k")
	log = log[1:]
	for _, x := range copied {
		if x.term > 2 {
			panic("term")
		}
	}
	if state != "leader" {
		panic("state")
	}
}
