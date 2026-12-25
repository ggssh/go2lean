// Package chanbad prints values that a local channel gives and that can be a Bad
// (issue #1047). The method of Bad runs in each function in Go.
package chanbad

import (
	"errors"
	"fmt"
	"io/fs"
	"os"

	"example.com/fmtcross/depchan"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

//lean:ensures true
func Send() {
	c := make(chan any, 2)
	c <- 1
	c <- Bad{1}
	<-c
	fmt.Println(<-c)
}

//lean:ensures true
func Goroutine() {
	c := make(chan error)
	go func() { c <- Bad{1} }()
	err := <-c
	fmt.Println(err)
}

//lean:ensures true
func CommaOk() {
	c := make(chan error, 1)
	c <- Bad{1}
	err, ok := <-c
	fmt.Println(ok)
	fmt.Println(err)
}

func fill(c chan any) { c <- Bad{1} }

//lean:ensures true
func Argument() {
	c := make(chan any, 1)
	fill(c)
	fmt.Println(<-c)
}

func fillAll(cs ...chan any) { cs[1] <- Bad{1} }

//lean:ensures true
func Variadic() {
	c := make(chan any, 1)
	fillAll(nil, c)
	fmt.Println(<-c)
}

//lean:ensures true
func Dependency() {
	c := make(chan any, 1)
	depchan.Send(c, any(Bad{1}))
	fmt.Println(<-c)
}

func fillC[C ~chan any](c C) { c <- Bad{1} }

//lean:ensures true
func TypeParam() {
	c := make(chan any, 1)
	fillC(c)
	fmt.Println(<-c)
}

//lean:ensures true
func Alias() {
	c := make(chan any, 1)
	d := c
	d <- Bad{1}
	fmt.Println(<-c)
}

//lean:ensures true
func SendOnly() {
	c := make(chan any, 1)
	var d chan<- any = c
	d <- Bad{1}
	fmt.Println(<-c)
}

type holder struct{ c chan any }

//lean:ensures true
func Struct() {
	c := make(chan any, 1)
	h := holder{c}
	h.c <- Bad{1}
	fmt.Println(<-c)
}

//lean:ensures true
func Field() {
	h := holder{make(chan any, 1)}
	h.c <- Bad{1}
	fmt.Println(<-h.c)
}

func full() chan any { c := make(chan any, 1); c <- Bad{1}; return c }

//lean:ensures true
func Result() {
	c := full()
	fmt.Println(<-c)
}

//lean:ensures true
func Assigned() {
	c := make(chan any, 1)
	c = full()
	fmt.Println(<-c)
}

//lean:ensures true
func TwoValues() {
	c, _ := make(chan any, 1), 1
	c, _ = pair()
	fmt.Println(<-c)
}

func pair() (chan any, int) { return full(), 1 }

//lean:ensures true
func Address() {
	c := make(chan any, 1)
	p := &c
	set(p)
	fmt.Println(<-c)
}

func set(p *chan any) { *p = full() }

func param(c chan any) { fmt.Println(<-c) }

//lean:ensures true
func Param() { param(full()) }

var global = make(chan any, 1)

//lean:ensures true
func Global() {
	fill(global)
	fmt.Println(<-global)
}

//lean:ensures true
func Method() {
	c := make(chan any, 1)
	f := func(d chan any) { d <- Bad{1} }
	f(c)
	fmt.Println(<-c)
}

//lean:ensures true
func InChannel() {
	c := make(chan any, 1)
	cs := make(chan chan any, 1)
	cs <- c
	(<-cs) <- Bad{1}
	fmt.Println(<-c)
}

func assigned(c chan any, n int) {
	if n > 0 {
		c = make(chan any, 1)
	}
	fmt.Println(<-c)
}

//lean:ensures true
func AssignedParam() { assigned(full(), 0) }

//lean:ensures true
func RangeValue() {
	for _, c := range []chan any{full()} {
		fmt.Println(<-c)
	}
}

func fillDeep(n int, c chan<- any) {
	if n > 0 {
		fillDeep(n-1, c)
		return
	}
	c <- Bad{1}
}

//lean:ensures true
func Deep() {
	c := make(chan any, 1)
	fillDeep(2, c)
	fmt.Println(<-c)
}

func keep(c chan any) { global = c }

//lean:ensures true
func KeptByCallee() {
	c := make(chan any, 1)
	keep(c)
	global <- Bad{1}
	fmt.Println(<-c)
}

type filler interface{ fill(c chan any) }

func (Bad) fill(c chan any) { c <- Bad{1} }

//lean:ensures true
func Interface() {
	c := make(chan any, 1)
	var f filler = Bad{1}
	f.fill(c)
	fmt.Println(<-c)
}

//lean:ensures true
func MethodExpr() {
	c := make(chan any, 1)
	Bad.fill(Bad{1}, c)
	fmt.Println(<-c)
}

func (Bad) second(c <-chan any, d chan any) { d <- Bad{1} }

//lean:ensures true
func MethodExprSecond() {
	c := make(chan any, 1)
	Bad.second(Bad{1}, nil, c)
	fmt.Println(<-c)
}

func (Bad) first(d chan any, c <-chan any) { d <- Bad{1} }

//lean:ensures true
func MethodExprFirst() {
	c := make(chan any, 1)
	Bad.first(Bad{1}, c, nil)
	fmt.Println(<-c)
}

func fillT[T any](c chan<- any, x T) { c <- x }

//lean:ensures true
func Generic() {
	c := make(chan any, 1)
	fillT(c, Bad{1})
	fmt.Println(<-c)
}

type box[T any] struct{ X T }

func fillBox[T any](c chan<- any, x T) { c <- box[T]{x} }

//lean:ensures true
func GenericBox() {
	c := make(chan any, 1)
	fillBox(c, Bad{1})
	fmt.Println(<-c)
}

//lean:ensures true
func Append() {
	c := make(chan any, 1)
	cs := append([]chan any(nil), c)
	cs[0] <- Bad{1}
	fmt.Println(<-c)
}

func namedResult(done chan bool) (c chan any) {
	c = make(chan any, 1)
	go func() {
		fmt.Println(<-c)
		done <- true
	}()
	return
}

//lean:ensures true
func NamedResult() {
	done := make(chan bool)
	namedResult(done) <- Bad{1}
	<-done
}

func namedLater(done chan bool) (c chan any) {
	c = make(chan any, 1)
	go printLater(c, done)
	return
}

func printLater(c chan any, done chan bool) {
	fmt.Println(<-c)
	done <- true
}

//lean:ensures true
func NamedLater() {
	done := make(chan bool)
	namedLater(done) <- Bad{1}
	<-done
}

//lean:ensures true
func Kept() {
	c := make(chan error, 1)
	_, err := os.Stat("/nope")
	c <- err
	mut(err)
	fmt.Println(<-c)
}

//lean:trusted
func mut(err error) {
	var pe *fs.PathError
	if errors.As(err, &pe) {
		pe.Err = Bad{1}
	}
}
