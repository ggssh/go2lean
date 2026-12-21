package reject

import (
	"sync"

	"example.com/pkgstatedep/lib"
)

//lean:ensures true
func Aliasing(xs []int) int {
	return lib.Shared(xs)
}

//lean:ensures true
func Deferred() {
	defer lib.Inc()
}

//lean:ensures true
func Literal() int {
	f := func() int { return lib.Inc() }
	return f()
}

//lean:ensures true
func Sync() int {
	var mu sync.Mutex
	mu.Lock()
	defer mu.Unlock()
	return lib.Count()
}

func next() int { return lib.Inc() }

//lean:ensures true
func DeferredIndirectly() {
	defer next()
}
