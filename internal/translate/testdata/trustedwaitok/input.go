// Package trustedwaitok has //lean:trusted functions with the forms of a wait
// for a goroutine that go2lean knows (issue #906): each one is accepted.
package trustedwaitok

import "sync"

//lean:trusted
func Pointer(s []int) {
	w := &sync.WaitGroup{}
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func New(s []int) {
	w := new(sync.WaitGroup)
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func Count(s []int, n int) {
	var w sync.WaitGroup
	w.Add(n)
	for i := range n {
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func Local(s []int) {
	a := make([]int, len(s))
	var w sync.WaitGroup
	w.Add(len(a))
	for i := range a {
		x := i
		go func() { defer w.Done(); s[x] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func Between(s []int) int {
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	n := 0
	for i := range 3 {
		if i == 1 {
			continue
		}
		n += func() int { return i }()
	}
	x, ok := <-c
	if ok {
		return x
	}
	return n
}

//lean:trusted
func Returned(s []int) int {
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	return <-c
}

//lean:trusted
func Init(s []int) int {
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	if x := <-c; x > 1 {
		return 1
	}
	return 2
}
