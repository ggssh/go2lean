// Package oldgo is in a module with an old Go version: the test file of the
// runner must build with it.
package oldgo

//lean:system
func Main() {
	ch := make(chan int, 1)
	ch <- 1
	<-ch
}

// LongLoop has too many statements for a delay before each one.
//
//lean:system
func LongLoop() {
	n := 0
	for i := 0; i < 300000; i++ {
		n++
	}
}
