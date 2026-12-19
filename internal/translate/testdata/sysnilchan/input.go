// Package nilchan sends on a nil channel: Go blocks forever (issue #185).
package sysnilchan

// Run deadlocks at the send on d. The model must not take d for c, the
// first channel of the program.
//
//lean:system
func Run() {
	c := make(chan int, 1)
	var d chan int
	d <- 1
	<-c
}
