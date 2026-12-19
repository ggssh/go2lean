// Package pipeline is a pipeline with invariants, for step 1 of
// docs/design/tla.md.
package sysalways

// Run sends three numbers through a stage and counts them.
//
// The proofs: no deadlock and no panic (Run.safe), so the numbers arrive in
// order, because the check in the loop panics if they do not. And in each
// reachable state, a number is in one place at most (Run.always_1), and the
// count is not more than three (Run.always_2).
//
//lean:system
//lean:always got + len(in) + len(out) <= 3
//lean:always 0 <= got && got <= 3
func Run() {
	in := make(chan int, 3)
	out := make(chan int, 3)
	go stage(in, out)
	for i := 0; i < 3; i++ {
		in <- i
	}
	close(in)
	got := 0
	last := -1
	for v := range out {
		if v <= last {
			panic("out of order")
		}
		last = v
		got++
	}
}

// stage copies in to out.
func stage(in <-chan int, out chan<- int) {
	for v := range in {
		out <- v
	}
	close(out)
}
