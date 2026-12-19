package syscallsreject

// Each construct here is an error in a concurrent program.
//
//lean:system
func Run() {
	ch := make(chan int, 1)
	down(3)
	defer add(1, 2)
	if add(1, 2) > 0 {
		ch <- 1
	}
	ch <- add(1, add(2, 3))
	total(1, 2)
	select {
	case ch <- add(1, 2):
	}
}

// down calls itself.
func down(n int) {
	if n > 0 {
		down(n - 1)
	}
}

func add(x, y int) int { return x + y }

func total(xs ...int) {}
