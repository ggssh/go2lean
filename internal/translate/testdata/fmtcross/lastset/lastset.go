// Package lastset gives a variable another value between its last assignment and a
// print (issue #1046). No code of the program writes an error of the standard
// library.
package lastset

import (
	"fmt"
	"os"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

//lean:ensures true
func Address() {
	var err error
	p := &err
	_, err = os.Stat("/nope")
	*p = Bad{1}
	fmt.Println(err)
}

//lean:ensures true
func Closure() {
	var err error
	set := func() { err = Bad{1} }
	_, err = os.Stat("/nope")
	set()
	fmt.Println(err)
}

//lean:ensures true
func Fallthrough(n int) {
	_, err := os.Stat("/nope")
	switch n {
	case 0:
		err = Bad{1}
		fallthrough
	case 1:
		fmt.Println(err)
	}
}

//lean:ensures true
func Goto() {
	i := 0
	_, err := os.Stat("/nope")
again:
	fmt.Println(err)
	err = Bad{1}
	i++
	if i < 2 {
		goto again
	}
}

//lean:ensures true
func Select(c, d chan int) {
	_, err := os.Stat("/nope")
	for range 2 {
		select {
		case <-c:
			err = Bad{1}
		case <-d:
			fmt.Println(err)
		}
	}
}

func setBad(p *error) { *p = Bad{1} }

//lean:ensures true
func Pointer() {
	_, err := os.Stat("/nope")
	setBad(&err)
	fmt.Println(err)
}

//lean:ensures true
func Goroutine(c, d chan int) {
	var err error
	go func() {
		<-c
		err = Bad{1}
		d <- 1
	}()
	_, err = os.Stat("/nope")
	c <- 1
	<-d
	fmt.Println(err)
}

func call(f func()) { f() }

//lean:ensures true
func Callback() {
	var err error
	f := func() { err = Bad{1} }
	_, err = os.Stat("/nope")
	call(f)
	fmt.Println(err)
}
