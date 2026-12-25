// Package sysvaluesreject has the uses of a slice or a map that a
// concurrent program cannot have: each one would give two names to the same
// elements, or needs something that the model does not have.
package sysvaluesreject

import (
	"maps"
	"slices"
	"sync"
)

type box struct {
	items []int
}

func grow(xs []int) []int {
	xs = append(xs, 1) // a change of a parameter
	return xs
}

func first(xs []int) []int {
	return xs // the caller has the elements too
}

func set(m map[int]int) {
	m[1] = 2 // a change of a parameter
}

func keep(xs []int, wg *sync.WaitGroup) {
	go func() { // the caller can still change xs
		defer wg.Done()
		_ = xs[0]
	}()
}

func reader(xs []int) {}

func change(xs []int, wg *sync.WaitGroup) {
	go func() { // the elements are those of the caller
		defer wg.Done()
		xs[0] = 1
	}()
}

//lean:system
func Run() {
	var wg sync.WaitGroup
	a := []int{1, 2}
	b := a            // a copy
	c := a[1:]        // a part with another name
	d := append(a, 3) // may have the elements of a
	e := box{items: a}
	f := e // a copy of a struct with a slice in it
	ch := make(chan []int, 1)
	ch <- a // the receiver and the sender have the elements
	a[0] = 5
	go reader(a) // a is changed above
	m := map[int]int{}
	n := m
	for k := range m { // the order is not fixed
		_ = k
	}
	for i := range a { // the loop changes a
		a = append(a, i)
	}
	s := "a"
	t := s + "b" // no operation on a string but == and !=
	u := s < t
	v := len(s)
	w := a == nil // an empty slice is the same value as nil
	var shared []int
	wg.Add(1)
	go func() {
		defer wg.Done()
		shared = append(shared, 1)
	}()
	for range shared { // a range over a shared slice
	}
	reader(shared) // a shared slice as an argument
	g := grow(nil)
	h := first(nil)
	set(nil)
	wg.Add(1)
	keep(nil, &wg)
	wg.Add(1)
	change(nil, &wg)
	wg.Wait()
	_, _, _, _, _, _, _, _, _, _, _, _ = b, c, d, f, n, t, u, v, w, g, h, e
}

// Clones: a clone has the memory of the rows, and a delete from an entry
// that is missing does nothing.
//
//lean:system
func Clones() {
	c := make(chan int, 1)
	go func() { c <- 1 }()
	<-c
	rows := [][]int{{1}}
	b := slices.Clone(rows)
	m := map[string][]int{"a": {1}}
	n := maps.Clone(m)
	d := map[string]map[string]int{"a": {"x": 1}}
	delete(d["z"], "x")
	if b[0][0] != 1 || n["a"][0] != 1 {
		panic("x")
	}
}
