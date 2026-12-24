// Package trustedlate has //lean:trusted functions that can write after they
// return, in a goroutine or in a function that the library keeps (issue #906):
// each one is an error.
package trustedlate

import (
	"context"
	"io"
	"net/http"
	"sync"
	"time"
)

//lean:trusted
func Go(s []int) { go func() { s[0] = 1 }() }

//lean:trusted
func Named(s []int) { go write(s) }

//lean:trusted
func write(s []int) { s[0] = 1 }

//lean:trusted
func Helper(s []int) { helper(s) }

//lean:trusted
func helper(s []int) { go write(s) }

//lean:trusted
func Var(s []int) {
	f := func() { s[0] = 1 }
	go func() { f() }()
}

//lean:trusted
func Timer(s []int) { time.AfterFunc(1, func() { s[0] = 1 }) }

//lean:trusted
func Context(c context.Context, s []int) { context.AfterFunc(c, func() { s[0] = 1 }) }

//lean:trusted
func Chan(s []int) {
	c := make(chan func(), 1)
	go func() { (<-c)() }()
	func() { c <- func() { s[0] = 1 } }()
}

// The wait is not for the write, or not on each path.
//
//lean:trusted
func NoWait(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		defer w.Done()
		s[0] = 1
	}()
}

//lean:trusted
func Return(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		defer w.Done()
		s[0] = 1
	}()
	if len(s) > 1 {
		return
	}
	w.Wait()
}

//lean:trusted
func If(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		defer w.Done()
		s[0] = 1
	}()
	if len(s) > 1 {
		w.Wait()
	}
}

//lean:trusted
func Early(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		w.Done()
		s[0] = 1
	}()
	w.Wait()
}

//lean:trusted
func Nested(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		defer w.Done()
		go func() { s[0] = 1 }()
	}()
	w.Wait()
}

//lean:trusted
func Two(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	go func() { defer w.Done(); s[1] = 1 }()
	w.Wait()
}

//lean:trusted
func Skip(s []int) {
	var w sync.WaitGroup
	w.Add(len(s))
	for i := range s {
		if i > 9 {
			continue
		}
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func Select(s []int) {
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	select {
	case <-c:
	case <-time.After(1):
	}
}

// After a panic the body does not wait.
//
//lean:trusted
func Recover(s []int) {
	defer func() { recover() }()
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	_ = s[1]
	<-c
}

//lean:trusted
//lean:may_panic
func MayPanic(s []int) {
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	_ = s[1]
	<-c
}

// Result writes the memory of its result later.
//
//lean:trusted
func Result() []int {
	r := []int{1}
	go func() { r[0] = 2 }()
	return r
}

//lean:trusted
func Fields() []int {
	b := &struct{ x []int }{[]int{1}}
	go func() { b.x[0] = 2 }()
	return b.x
}

type trip func()

func (t trip) RoundTrip(*http.Request) (*http.Response, error) { t(); return nil, io.EOF }

//lean:trusted
func Transport() []int {
	r := []int{1}
	http.DefaultTransport = trip(func() { r[0] = 2 })
	return r
}
