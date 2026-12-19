// Package calls has calls of functions in a concurrent program. Each check
// panics if the model gives a result that Go does not.
package syscalls

// Run has no panic.
//
//lean:system
//lean:always n <= 5
func Run() {
	n := 5
	a, b := swap(1, 2)
	if a != 2 || b != 1 {
		panic("swap")
	}
	s := sum3(1, 2, 3)
	if s != 6 {
		panic("sum3")
	}
	var c int
	c = clamp(9)
	if c != 3 {
		panic("clamp")
	}
	_, d := swap(4, 5)
	if d != 4 {
		panic("blank")
	}
	// The condition n <= 5 is about the variables of Run also while Run is
	// in a call: the first variable of park is 99.
	ch := make(chan int, 1)
	park(99, ch)
	v := take(ch)
	if v != 99 || n != 5 {
		panic("park")
	}
	done := make(chan int)
	go notify(done)
	<-done
}

func swap(x, y int) (int, int) { return y, x }

// sum3 calls add, and add is also called from notify in another goroutine.
func sum3(x, y, z int) int {
	t := add(x, y)
	t = add(t, z)
	return t
}

func add(x, y int) int { return x + y }

// clamp has a named result, and returns in the middle.
func clamp(x int) (r int) {
	r = x
	if r > 3 {
		r = 3
		return
	}
	return r
}

func park(big int, ch chan<- int) { ch <- big }

func take(ch <-chan int) int {
	v := <-ch
	return v
}

func notify(done chan<- int) {
	v := add(20, 22)
	if v != 42 {
		panic("add in a goroutine")
	}
	done <- v
}
