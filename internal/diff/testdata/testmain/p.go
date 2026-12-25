// Package testmain has a TestMain that can end the process before the tests.
package testmain

//lean:system
func Prog() {
	ch := make(chan int, 1)
	ch <- 1
	<-ch
}
