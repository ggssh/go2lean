// Package values has one program for each form of value in a concurrent
// program. The end of each name says what the search must find: OK, Panic,
// Race or Invariant. Each program checks its own results and panics on a
// wrong one, so Go and the model agree if they give the same answer.
package values

import (
	"maps"
	"slices"
	"sync"
)

type point struct {
	x, y int
	name string
}

type node struct {
	log    []int
	commit int
	peers  map[string]int
}

func must(ok bool) {
	if !ok {
		panic("wrong")
	}
}

// Strings are equal or not.
//
//lean:system
func StringsOK() {
	state := "follower"
	var empty string
	must(empty == "")
	must(state != "leader")
	state = "leader"
	must(state == "leader")
	ch := make(chan string, 1)
	ch <- state
	got := <-ch
	must(got == "leader")
	close(ch)
	got, ok := <-ch
	must(got == "" && !ok)
}

// A struct is a value: an assignment copies it.
//
//lean:system
func StructOK() {
	p := point{x: 1, name: "a"}
	q := p
	q.x = 5
	q.y++
	must(p.x == 1 && q.x == 5 && q.y == 1 && p.y == 0)
	must(p != q)
	q = point{1, 0, "a"}
	must(p == q)
	var z point
	must(z.x == 0 && z.name == "")
	ch := make(chan point, 1)
	ch <- p
	r := <-ch
	must(r == p)
	close(ch)
	r = <-ch
	must(r == z && r.name == "")
}

func double(p point) point {
	p.x *= 2
	return p
}

// A struct parameter and a struct result are copies.
//
//lean:system
func StructCallOK() {
	p := point{x: 2}
	q := double(p)
	must(p.x == 2 && q.x == 4)
}

// An array is a value.
//
//lean:system
func ArrayOK() {
	var a [3]int
	a[1] = 7
	b := a
	b[0] = 1
	must(a[0] == 0 && b[0] == 1 && b[1] == 7 && len(a) == 3)
	must(a != b)
	c := [3]int{0, 7}
	must(a == c)
	sum := 0
	for i, v := range a {
		sum += i * v
	}
	must(sum == 7)
	var grid [2][2]int
	grid[1][0] = 3
	grid[1][0]++
	must(grid[1][0] == 4 && grid[0][0] == 0)
}

// A slice: append, len, an element, a part.
//
//lean:system
func SliceOK() {
	var s []int
	must(len(s) == 0)
	s = append(s, 1, 2)
	s = append(s, 3)
	must(len(s) == 3 && s[0] == 1 && s[2] == 3)
	s[1] = 20
	s[1] += 2
	must(s[1] == 22)
	t := slices.Clone(s)
	t[0] = 100
	must(s[0] == 1 && t[0] == 100)
	s = s[1:]
	must(len(s) == 2 && s[0] == 22)
	s = s[:1]
	must(len(s) == 1)
	u := make([]int, 2)
	must(len(u) == 2 && u[1] == 0)
	u[0], u[1] = 5, 6
	u[0], u[1] = u[1], u[0]
	must(u[0] == 6 && u[1] == 5)
	total := 0
	for _, v := range t {
		total += v
	}
	must(total == 125)
	w := []string{"a", "b"}
	must(w[1] == "b")
	s = nil
	must(len(s) == 0)
}

// A map: a read of a key that is not there, delete, the two-value read.
//
//lean:system
func MapOK() {
	m := map[string]int{"a": 1}
	m["b"] = 2
	m["a"]++
	must(m["a"] == 2 && m["b"] == 2 && m["c"] == 0 && len(m) == 2)
	v, ok := m["c"]
	must(v == 0 && !ok)
	v, ok = m["b"]
	must(v == 2 && ok)
	delete(m, "a")
	delete(m, "zz")
	must(len(m) == 1)
	c := maps.Clone(m)
	c["b"] = 9
	must(m["b"] == 2 && c["b"] == 9)
	var none map[int]bool
	must(none == nil && !none[3] && len(none) == 0)
	delete(none, 3)
	must(none == nil)
	n := make(map[int]bool)
	must(n != nil)
	n[3] = true
	n[-1] = true
	must(n[3] && n[-1] && !n[0])
	sets := map[int][]int{}
	sets[1] = append(sets[1], 4)
	sets[1] = append(sets[1], 5)
	must(len(sets[1]) == 2 && sets[1][1] == 5 && len(sets[2]) == 0)
}

// Values in values.
//
//lean:system
func NestedOK() {
	nodes := make([]node, 2)
	nodes[0].log = append(nodes[0].log, 7)
	nodes[0].commit = 1
	nodes[1].peers = map[string]int{}
	nodes[1].peers["a"] = 3
	must(len(nodes[0].log) == 1 && nodes[0].log[0] == 7 && len(nodes[1].log) == 0)
	must(nodes[1].peers["a"] == 3 && nodes[0].peers == nil)
	n := node{log: []int{1, 2}, commit: 2}
	n.log[1] = 5
	must(n.log[1] == 5)
	count := 0
	for i := range nodes {
		count += len(nodes[i].log)
	}
	must(count == 1)
}

func sum(xs []int) int {
	total := 0
	for _, x := range xs {
		total += x
	}
	return total
}

func build(n int) []int {
	var out []int
	for i := range n {
		out = append(out, i)
	}
	return out
}

// A slice as an argument and as a result.
//
//lean:system
func SliceCallOK() {
	xs := build(4)
	total := sum(xs)
	must(total == 6 && len(xs) == 4)
}

// An index past the end.
//
//lean:system
func IndexPanic() {
	s := []int{1}
	i := 1
	s[i] = 2
}

// A read past the end.
//
//lean:system
func ReadPanic() {
	s := []int{1}
	i := -1
	must(s[i] == 0)
}

// A part past the end.
//
//lean:system
func SlicePanic() {
	s := []int{1, 2}
	n := 3
	s = s[n:]
}

// A write to a nil map.
//
//lean:system
func NilMapPanic() {
	var m map[int]int
	m[1] = 1
}

// A slice of the main goroutine, changed by two goroutines with a lock.
//
//lean:system
//lean:always len(log) <= 2
//lean:always forall i < len(log) :: log[i] == 7
func SharedSliceOK() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	var log []int
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			mu.Lock()
			log = append(log, 7)
			mu.Unlock()
		}()
	}
	wg.Wait()
	must(len(log) == 2 && log[0] == 7)
}

// The same with no lock.
//
//lean:system
func SharedSliceRace() {
	var wg sync.WaitGroup
	var log []int
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			log = append(log, 7)
		}()
	}
	wg.Wait()
}

// An element of a shared slice, with no lock.
//
//lean:system
func SharedElementRace() {
	var wg sync.WaitGroup
	seen := make([]int, 2)
	wg.Add(1)
	go func() {
		defer wg.Done()
		seen[0] = 1
	}()
	seen[0] = 2
	wg.Wait()
}

// A shared map with no lock.
//
//lean:system
func SharedMapRace() {
	var wg sync.WaitGroup
	m := map[string]int{}
	wg.Add(1)
	go func() {
		defer wg.Done()
		m["a"] = 1
	}()
	must(m["b"] == 0)
	wg.Wait()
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

// A struct with a lock, a map and a slice.
//
//lean:system
//lean:always len(s.order) <= 1 && len(s.data) <= 1
//lean:always forall i < len(s.order) :: s.order[i] == "k"
func StoreOK() {
	s := &store{data: map[string]int{}}
	var wg sync.WaitGroup
	for i := range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			s.put("k", i)
		}()
	}
	wg.Wait()
	s.mu.Lock()
	must(len(s.order) == 1 && s.order[0] == "k")
	s.mu.Unlock()
}

// A slice that does not change, read by two goroutines.
//
//lean:system
func FrozenOK() {
	xs := []int{1, 2, 3}
	var wg sync.WaitGroup
	results := make(chan int, 2)
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			results <- xs[0] + xs[2]
		}()
	}
	wg.Wait()
	a := <-results
	must(a == 4)
}

// A slice goes to another goroutine on a channel.
//
//lean:system
func SendSliceOK() {
	ch := make(chan []int)
	done := make(chan int)
	go func() {
		got := <-ch
		got[0] = 9
		done <- len(got) + got[0]
	}()
	batch := []int{1, 2}
	ch <- slices.Clone(batch)
	n := <-done
	must(n == 11 && batch[0] == 1)
}

// An invariant with a forall that is false in a reachable state.
//
//lean:system
//lean:always forall i < len(votes) :: votes[i] <= 1
func ForallInvariant() {
	votes := make([]int, 3)
	var mu sync.Mutex
	var wg sync.WaitGroup
	for i := range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			mu.Lock()
			votes[i+1] += i + 1
			mu.Unlock()
		}()
	}
	wg.Wait()
}

type rec struct {
	a [2]byte
	n int
}

// The zero value of a fixed array has its elements (issue #388): make,
// a missing key of a map, a receive from a closed channel, and var.
//
//lean:system
func ZeroArraysOK() {
	b := make([][2]byte, 2)
	must(len(b[1]) == 2 && b[1][1] == 0)
	b[1][1] = 7
	must(b[1][1] == 7 && len(b[0]) == 2)
	rs := make([]rec, 1)
	must(len(rs[0].a) == 2)
	m := map[int][2]byte{}
	must(len(m[5]) == 2)
	mr := map[int]rec{}
	must(len(mr[5].a) == 2)
	ch := make(chan [2]byte, 1)
	close(ch)
	v := <-ch
	must(len(v) == 2 && v[0] == 0)
	rc := make(chan rec, 1)
	close(rc)
	r := <-rc
	must(len(r.a) == 2)
	var z [2][3]byte
	must(len(z[1]) == 3)
}
