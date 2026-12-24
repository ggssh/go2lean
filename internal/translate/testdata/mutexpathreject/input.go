// Package mutexpathreject has misuses of a mutex in the cases of a switch and a
// select, and of a mutex that is a variable of the function (issue #972). Go
// ends each one with a fatal error or a deadlock.
package mutexpathreject

import "sync"

var mu sync.Mutex

func Case(a int) int {
	var mu sync.Mutex
	mu.Lock()
	defer mu.Unlock()
	switch a {
	case 1:
		defer mu.Unlock()
	}
	return 1
}

func Case2(a int) int {
	mu.Lock()
	switch {
	case a >= 0:
		defer mu.Unlock()
		defer mu.Unlock()
	default:
		defer mu.Unlock()
		mu.Unlock()
	}
	return 2
}

func NoDefer() int {
	switch {
	default:
		mu.Lock()
		mu.Lock()
	}
	return 3
}

func HeldBefore(a int) int {
	mu.Lock()
	switch a {
	case 1:
		mu.Lock()
	}
	return 4
}

func AllCases(a int) int {
	switch a {
	case 1:
		mu.Lock()
	default:
		mu.Lock()
	}
	mu.Lock()
	return 5
}

func Fall(a int) int {
	switch a {
	case 1:
		defer mu.Unlock()
		fallthrough
	case 2:
		defer mu.Unlock()
	}
	return 6
}

func TypeSwitch(a any) int {
	mu.Lock()
	switch a.(type) {
	case int:
		mu.Unlock()
		mu.Unlock()
	}
	return 7
}

func Select(c chan int) int {
	mu.Lock()
	defer mu.Unlock()
	select {
	case <-c:
		defer mu.Unlock()
	default:
		mu.Lock()
	}
	return 8
}

func Nested(a int) int {
	for a > 0 {
		switch {
		case a > 1:
			if a > 2 {
				mu.Lock()
				mu.Lock()
			}
		}
		a--
	}
	return 9
}

func ReadTwice() int {
	var rw sync.RWMutex
	rw.RLock()
	defer rw.RUnlock()
	defer rw.RUnlock()
	return 10
}

func ReadUnlockTwice() int {
	var rw sync.RWMutex
	rw.RLock()
	rw.RLock()
	rw.RUnlock()
	rw.RUnlock()
	rw.RUnlock()
	return 11
}

func BothKinds() int {
	var rw sync.RWMutex
	rw.Lock()
	defer rw.RUnlock()
	defer rw.Unlock()
	return 12
}

func BothKindsCase(a int) int {
	var rw sync.RWMutex
	rw.Lock()
	defer rw.RUnlock()
	switch a {
	case 1:
		defer rw.Unlock()
	}
	return 13
}

func NeverLocked() int {
	var mu sync.Mutex
	defer mu.Unlock()
	return 14
}

func NeverLocked2() int {
	mu := sync.Mutex{}
	mu.Unlock()
	return 15
}

func Element() int {
	var a [2]sync.Mutex
	a[0].Lock()
	a[1].Unlock()
	return 16
}

func ElementTwice() int {
	var a [2]sync.Mutex
	a[0].Lock()
	defer a[0].Unlock()
	defer a[0].Unlock()
	return 17
}

func OnePath(a bool) int {
	var rw sync.RWMutex
	rw.RLock()
	if a {
		defer rw.RUnlock()
	}
	rw.RUnlock()
	return 18
}

func Shadow() int {
	mu.Lock()
	{
		var mu sync.Mutex
		mu.Lock()
		mu.Unlock()
	}
	mu.Lock()
	return 19
}

func Range(n int) int {
	for range n {
		mu.Lock()
		mu.Lock()
	}
	return 20
}

func lock(m *sync.Mutex) { m.Lock() }

// Another function locks the mutex: only the address is an error.
func Helper() int {
	var mu sync.Mutex
	lock(&mu)
	mu.Unlock()
	return 1
}

func InitIf(a bool) int {
	mu.Lock()
	if mu.Lock(); a {
		return 2
	}
	return 1
}

func InitSwitch(a int) int {
	mu.Lock()
	switch mu.Lock(); a {
	case 1:
		return 2
	}
	return 1
}

func InitTypeSwitch(a any) int {
	var mu sync.Mutex
	mu.Lock()
	switch mu.Lock(); a.(type) {
	}
	return 1
}

func InitFor() int {
	mu.Lock()
	for mu.Lock(); ; {
		return 1
	}
}

func Literal() int {
	f := func(x int) int {
		var mu sync.Mutex
		mu.Lock()
		mu.Lock()
		return x
	}
	return f(1)
}

func VarValue() int {
	var mu = sync.Mutex{}
	mu.Unlock()
	return 1
}

func Address() int {
	mu := &sync.Mutex{}
	mu.Unlock()
	return 1
}

func New() int {
	mu := new(sync.Mutex)
	mu.Unlock()
	return 1
}
