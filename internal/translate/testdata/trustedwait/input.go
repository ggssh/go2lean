// Package trustedwait has //lean:trusted functions that start a goroutine that
// writes, and a wait that go2lean does not know, or that is not a wait for the
// goroutine (issue #906): each one that is in the "not a wait" part can return
// before the write, and each function is an error.
package trustedwait

import "sync"

// The wait is a good one in this part, but go2lean does not know its form.

//lean:trusted
func Param(w *sync.WaitGroup, s []int) {
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func Loop(s []int) {
	for i := range s {
		c := make(chan int)
		go func() { defer close(c); s[i] = 1 }()
		<-c
	}
}

//lean:trusted
func Map(s []int, m map[int]int) {
	var w sync.WaitGroup
	w.Add(len(m))
	for k := range m {
		go func() { defer w.Done(); s[k] = 1 }()
	}
	w.Wait()
}

// This part has things that are not a wait.

//lean:trusted
func Alias(p *sync.WaitGroup, s []int) {
	w := p
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	p.Done()
	w.Wait()
}

//lean:trusted
func ParamChan(c chan int, s []int) {
	go func() { defer close(c); s[0] = 1 }()
	<-c
}

//lean:trusted
func AliasChan(d chan int, s []int) {
	c := d
	go func() { defer close(c); s[0] = 1 }()
	<-c
}

//lean:trusted
func Sends(s []int) {
	c := make(chan int, 1)
	c <- 1
	go func() { defer close(c); s[0] = 1 }()
	<-c
}

//lean:trusted
func Other(s []int) {
	var v, w sync.WaitGroup
	v.Add(1)
	w.Add(1)
	go func() { defer v.Done(); s[0] = 1 }()
	w.Done()
	w.Wait()
}

//lean:trusted
func OtherChan(s []int) {
	c, d := make(chan int), make(chan int, 1)
	d <- 1
	go func() { defer close(c); s[0] = 1 }()
	<-d
}

type group struct{ sync.WaitGroup }

func (g *group) Go(f func()) { go f() }

func (g *group) Done() {}

//lean:trusted
func Own(s []int) {
	var w group
	w.Go(func() { s[0] = 1 })
	w.Wait()
}

//lean:trusted
func OwnDone(s []int) {
	var w group
	w.Add(0)
	go func() { defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func Zero(s []int) {
	var w sync.WaitGroup
	w.Add(0)
	go func() { defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func NoAdd(s []int) {
	var w sync.WaitGroup
	go func() { defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func AddLate(s []int) {
	var w sync.WaitGroup
	go func() { defer w.Done(); s[0] = 1 }()
	w.Add(1)
	w.Wait()
}

//lean:trusted
func AddInside(s []int) {
	var w sync.WaitGroup
	go func() {
		w.Add(1)
		go func() { defer w.Done(); s[0] = 1 }()
	}()
	w.Wait()
}

//lean:trusted
func AddCall(s []int, f func() int) {
	var w sync.WaitGroup
	w.Add(f())
	for i := range f() {
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func AddOther(s, x []int) {
	var w sync.WaitGroup
	w.Add(len(x))
	for i := range s {
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func AddCount(s []int, n, k int) {
	var w sync.WaitGroup
	w.Add(k)
	for i := range n {
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func AddString(s []int, x string) {
	var w sync.WaitGroup
	w.Add(len(x))
	for i := range x {
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func AddFor(s []int) {
	var w sync.WaitGroup
	w.Add(len(s))
	for i := 0; i < 2*len(s); i++ {
		go func() { defer w.Done(); s[i/2] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func AddOnce(s []int) {
	var w sync.WaitGroup
	w.Add(len(s))
	for i := range s {
		go func() { defer w.Done(); s[i] = 1 }()
		go func() { defer w.Done(); s[i] = 2 }()
	}
	w.Wait()
}

//lean:trusted
func AddTwo(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	for i := range s {
		go func() { defer w.Done(); s[i] = 1 }()
	}
	w.Wait()
}

//lean:trusted
func DoneTwo(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); defer w.Done(); s[0] = 1 }()
	w.Wait()
}

//lean:trusted
func DoneNow(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	w.Done()
	w.Wait()
}

//lean:trusted
func DoneCalled(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	func() { defer w.Done() }()
	w.Wait()
}

//lean:trusted
func DoneValue(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	f := w.Done
	f()
	w.Wait()
}

//lean:trusted
func Address(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	func(w *sync.WaitGroup) { w.Done() }(&w)
	w.Wait()
}

//lean:trusted
func WaitBefore(s []int) {
	var w sync.WaitGroup
	w.Wait()
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
}

//lean:trusted
func WaitInside(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	go func() { w.Wait() }()
}

//lean:trusted
func WaitGoto(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	if len(s) > 1 {
		goto end
	}
	w.Wait()
end:
}

//lean:trusted
func WaitCond(s []int) {
	c := make(chan int)
	go func() { defer close(c); s[0] = 1 }()
	if x := len(s); x > 1 {
		<-c
	}
}

//lean:trusted
func WaitAnd(s []int) {
	c := make(chan bool)
	go func() { defer close(c); s[0] = 1 }()
	_ = len(s) > 1 && <-c
}

//lean:trusted
func First(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() {
		defer func() { s[0] = 1 }()
		defer w.Done()
	}()
	w.Wait()
}

//lean:trusted
func FirstChan(s []int) {
	c := make(chan int)
	go func() {
		defer func() { s[0] = 1 }()
		defer close(c)
	}()
	<-c
}

//lean:trusted
func Nil(s []int) {
	var w sync.WaitGroup
	w.Add(1)
	go func() { defer w.Done(); s[0] = 1 }()
	go func() {}()
	go write(s)
	w.Wait()
}

//lean:trusted
func write(s []int) { s[0] = 1 }

// After a panic these do not wait, and the program goes on.

var n int

//lean:trusted
func RecoverCall(s []int) {
	defer func() { recover() }()
	c := make(chan int)
	go func() { defer close(c); write(s) }()
	_ = s[1]
	<-c
}

//lean:trusted
func RecoverState(s []int) {
	defer func() { recover() }()
	c := make(chan int)
	go func() { defer close(c); n++ }()
	_ = s[1]
	<-c
}

//lean:trusted
func RecoverValue(s []int) {
	defer func() { recover() }()
	f := func() { s[0] = 1 }
	c := make(chan int)
	go func() { defer close(c); f() }()
	_ = s[1]
	<-c
}

//lean:trusted
func RecoverLocal(s []int) {
	defer func() { recover() }()
	x := s
	c := make(chan int)
	go func() { defer close(c); x[0]++ }()
	_ = s[1]
	<-c
}

// Once gives the goroutine a function of the library that calls the literal.
//
//lean:trusted
func Once(s []int) {
	x := sync.OnceFunc(func() { s[0] = 1 })
	go x()
}
