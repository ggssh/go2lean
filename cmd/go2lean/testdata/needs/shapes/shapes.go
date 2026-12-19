// Package shapes has contracts. go2lean needs looks at the code that they
// reach: Label and Width, but not Unused.
package shapes

import (
	"os"
	"strconv"
)

// Label gives a label for a size.
//
//lean:ensures len(result) >= 0
func Label(size int) string {
	if os.Getppid() == 0 {
		return "none"
	}
	return Width(size)
}

// Width gives the width of a size as text.
func Width(size int) string {
	return strconv.Itoa(size) + strconv.Itoa(os.Getppid())
}

// Unused is reached by no contract.
func Unused(xs []string) int {
	ch := make(chan int, 1)
	ch <- len(xs)
	return <-ch + os.Getpid()
}
