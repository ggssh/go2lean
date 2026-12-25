package inside

import (
	"net/http"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"time"
)

// The expressions of a construct that has no model: each library call in them
// is in the list.
//
//lean:system
func Operands() {
	n := 1
	switch n {
	case os.Getpid(), len(http.StatusText(1)):
	case 7:
	}
	var a atomic.Int64
	var v any
	switch s := strconv.Itoa(n); w := any(strings.ToUpper(s)).(type) {
	case string:
		os.Exit(len(w))
	}
	switch v.(type) {
	}
	os.Setenv(strings.ToLower("a"), "b"+strings.Title("c"))
	http.Head(strconv.Quote(strings.TrimSpace(strings.Repeat("x", int(a.Load())))))
	time.Unix(0, int64(len(slices.Clone([]int{os.Getppid()})))).Add(time.Until(time.Time{})).Unix()
	for range strings.Fields(os.Getenv("d")) {
	}
	for range map[int]string{os.Getuid(): ""} {
	}
}

// A break and a continue of a loop with no model are not errors of their own,
// and a defer in it is a defer in a loop.
//
//lean:system
func Loops(done chan int) {
	m := map[int]int{1: 1}
	for k := range m {
		if k == 1 {
			continue
		}
		defer close(done)
		break
	}
	for range func(yield func() bool) {} {
		if len(m) == 1 {
			continue
		}
		defer close(done)
		break
	}
	for _, x := range slices.Backward([]int{1}) {
		if x == 1 {
			continue
		}
		os.Getpid()
		break
	}
	xs := []int{1}
	for i := range xs {
		xs[i] = 2
		if i == 1 {
			continue
		}
		os.Getppid()
		break
	}
	for _, y := range [][]int{{1}} {
		if len(y) == 1 {
			continue
		}
		os.Getuid()
		break
	}
	i := 0
	for i = range xs {
		if i == 1 {
			continue
		}
		os.Getgid()
		break
	}
	ys := []int{1}
	go func() { ys[0] = 1 }()
	for range ys {
		os.Geteuid()
		break
	}
}

// The same for a string, and for a target that is not a variable.
//
//lean:system
func MoreLoops() {
	for range strings.ToTitle("ab") {
		if len(os.Getenv("e")) == 1 {
			continue
		}
		os.Getegid()
		break
	}
	var ks [1]int
	for ks[0] = range 3 {
		if ks[0] == 1 {
			continue
		}
		os.Getpagesize()
		break
	}
}
