// Package pipelinebad is examples/pipeline with a condition that is false.
package pipelinebad

// Run fills in with three numbers, so the condition is false after the third
// send.
//
//lean:system
//lean:always len(in) + len(out) <= 2
func Run() {
	in := make(chan int, 3)
	out := make(chan int, 3)
	go stage(in, out)
	for i := 0; i < 3; i++ {
		in <- i
	}
	close(in)
	for range out {
	}
}

func stage(in <-chan int, out chan<- int) {
	for v := range in {
		out <- v
	}
	close(out)
}
