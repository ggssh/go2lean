// Package depchan gets the channels of packages chanok and chanbad (issue #1047).
package depchan

func Drain[E any](c <-chan E) {
	for len(c) > 0 {
		<-c
	}
}

func Send[E any](c chan<- E, x E) { c <- x }

func Param[C ~chan any](c C) {}

func Many(c ...<-chan any) {}
