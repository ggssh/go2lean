package lib

import "time"

type counter int

var n counter = 6

// Inc changes a package-level variable of lib.
func Inc() int {
	n++
	return int(n)
}

// Count reads it.
func Count() int { return int(n) }

func Add(delta int) int {
	n += counter(delta)
	return int(n)
}

func Tick() int {
	_ = time.Now()
	return int(n)
}

// Twice has no state.
func Twice(x int) int { return 2 * x }

//lean:heap
type node struct {
	value int
}

var saved *node

func Save(v int) { saved = &node{value: v} }

func Saved() int {
	if saved == nil {
		return 0
	}
	return saved.value
}

func Shared(xs []int) int { return int(n) + len(xs) }

//lean:may_panic
func Fail() {
	n++
	panic("from lib")
}
