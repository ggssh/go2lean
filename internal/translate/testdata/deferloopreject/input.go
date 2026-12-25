// Package deferloopreject has defer statements in a loop, and deferred calls,
// that have no model.
package deferloopreject

import (
	"net/http"
	"sync"
)

func first(xs []int) {
	if len(xs) > 0 && xs[0] < 0 {
		panic("neg")
	}
}

// Before writes the slice in the next pass, and Go gives the deferred call of
// the pass before the new value.
func Before(xs []int) int {
	for i := 0; i < 3; i++ {
		if len(xs) > 0 {
			xs[0] = i - 1
		}
		defer first(xs)
	}
	return len(xs)
}

// Outer writes it in the outer loop.
func Outer(xs []int) int {
	for i := 0; i < 3; i++ {
		if len(xs) > 0 {
			xs[0] = i - 1
		}
		for range 2 {
			defer first(xs)
		}
	}
	return len(xs)
}

// Read has no write, so it is not an error.
func Read(xs []int) int {
	for range 3 {
		defer first(xs)
	}
	return len(xs)
}

var mu sync.Mutex

func Lock(n int) int {
	for i := 0; i < n; i++ {
		mu.Lock()
		defer mu.Unlock()
	}
	return n
}

func Value(stop func()) int {
	defer stop()
	return 1
}

func Literal(n int) int {
	defer func() { n++ }()
	return n
}

func Builtin(m map[int]int) int {
	defer delete(m, 1)
	return 1
}

func Body(r *http.Response) int {
	defer r.Body.Close()
	return 1
}
