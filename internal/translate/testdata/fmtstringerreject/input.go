package fmtstringerreject

import (
	"fmt"
	"log"
)

var n int

// The reproducers of issue #643: the methods write a variable of the package.
type E struct{ A int }

func (e *E) Error() string { n++; return "e" }

//lean:ensures true
func C() string { return fmt.Sprintf("%v", &E{}) }

type S struct{ A int }

func (s S) String() string { n++; return "s" }

//lean:ensures true
func B(s S) { fmt.Println(s) }

// A write through the receiver.
type Counter struct{ Reads int }

func (c *Counter) String() string { c.Reads++; return "c" }

//lean:ensures true
func Count(c *Counter) { log.Printf("%v", c) }

// A read of a variable that the package changes, and a call of a function that
// writes.
var Verbose = false

func SetVerbose() { Verbose = true }

type R struct{}

func (R) String() string {
	if Verbose {
		return "verbose"
	}
	return "r"
}

//lean:ensures true
func Read(r R) { fmt.Println(r) }

func bump() int { n++; return n }

type Calls struct{}

func (Calls) String() string { return fmt.Sprint(bump()) }

//lean:ensures true
func Call(c Calls) { fmt.Println(c) }

// An effect behind a field that fmt walks.
type Wrap struct{ Inner S }

//lean:ensures true
func InStruct(w Wrap) { fmt.Println(w) }

// Through an error interface and an interface method.
//
//lean:ensures true
func ViaError(err error) { fmt.Println(err) }
