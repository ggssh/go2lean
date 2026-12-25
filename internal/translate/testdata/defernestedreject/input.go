// Package defernestedreject has defer statements in a nested block with no
// model, and deferred Unlocks that are a fatal error (issue #928).
package defernestedreject

import "sync"

var mu sync.Mutex

func must(x int) {
	if x < 0 {
		panic("neg")
	}
}

func Unlocked(a int) int {
	mu.Lock()
	if a > 1 {
		defer mu.Unlock()
	}
	mu.Unlock()
	return a
}

func UnlockedSwitch(a int) int {
	mu.Lock()
	switch a {
	case 1:
		defer mu.Unlock()
	}
	mu.Unlock()
	return a
}

func Goto(a int) int {
	i := 0
again:
	if i < a && a < 9 {
		defer must(i - 3)
		i++
		goto again
	}
	return i
}

func Literal(a int) int {
	f := func() int {
		if a > 0 {
			defer must(a - 2)
		}
		return 3
	}
	return f()
}

func Fallthrough(a int) int {
	switch {
	case a > 5:
		defer must(a - 7)
		fallthrough
	case a > 3:
		defer must(a - 4)
	}
	return a
}

func Twice(a int) int {
	mu.Lock()
	defer mu.Unlock()
	defer mu.Unlock()
	return a
}

// TwoPaths can unlock twice.
func TwoPaths(a int) int {
	mu.Lock()
	if a > 1 {
		defer mu.Unlock()
	}
	defer mu.Unlock()
	return a
}

var rw sync.RWMutex

// Either defers the wrong one on one of its paths.
func Either(a int) int {
	rw.Lock()
	if a > 1 {
		defer rw.RUnlock()
	} else {
		defer rw.Unlock()
	}
	return a
}
