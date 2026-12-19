// Package unordered has an assertion that a schedule makes false.
package unordered

// Run takes two numbers from two goroutines. They can arrive in each order,
// so the panic can run.
//
//lean:system
func Run() {
	ch := make(chan int)
	go send(ch, 1)
	go send(ch, 2)
	a := <-ch
	b := <-ch
	if a > b {
		panic("out of order")
	}
}

func send(ch chan<- int, v int) {
	ch <- v
}
