// Package trustedlateok has //lean:trusted functions with goroutines that
// write nothing after the function returns (issue #906): each one is accepted.
package trustedlateok

import (
	"net/http"
	"sync"
	"time"
)

//lean:trusted
func One(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		defer w.Done()
		s[0] = 1
	}()
	w.Wait()
}

//lean:trusted
func Each(s []int) {
	var w sync.WaitGroup
	for i := range s {
		w.Add(1)
		go func() {
			defer w.Done()
			s[i] = 1
		}()
	}
	w.Wait()
}

//lean:trusted
func All(s []int) {
	var w sync.WaitGroup
	w.Add(len(s))
	for i := range s {
		go func() {
			defer w.Done()
			defer func() { recover() }()
			s[i] = 1
		}()
	}
	w.Wait()
}

//lean:trusted
func Done(s []int) {
	c := make(chan struct{})
	go func() {
		defer close(c)
		s[0] = 1
	}()
	<-c
}

//lean:trusted
func Read(s []int) int {
	c := make(chan int, 1)
	go func() { c <- s[0] }()
	return <-c
}

//lean:trusted
func ReadRecover(s []int) {
	defer func() { recover() }()
	c := make(chan struct{})
	go func() {
		defer close(c)
		_ = s[0]
	}()
	<-c
}

//lean:trusted
func Fresh() []int {
	c := make(chan int, 1)
	go func() { c <- 1 }()
	return []int{<-c}
}

//lean:trusted
func Timer(s []int) { time.AfterFunc(1, func() { _ = s[0] }).Stop() }

//lean:trusted
func Transport() {
	var t http.RoundTripper = &http.Transport{MaxIdleConns: 1}
	http.DefaultTransport = t
}
