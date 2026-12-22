package fmtpurestdvalues

import (
	"expvar"
	"fmt"
	"net/http"
	"os/exec"
	"sync"
)

// String methods that make a value of a type of the standard library and
// run its methods through an interface or through fmt (issue #787): the
// rule checks the methods of the types of the program only, so each is
// rejected.

var hits int

func bump(w http.ResponseWriter, r *http.Request) { hits++ }

func count() any {
	hits++
	return hits
}

// h1: a package function as an http.HandlerFunc, called through an
// interface, writes a variable.
type H1 int

func (a H1) String() string {
	var h interface {
		ServeHTTP(http.ResponseWriter, *http.Request)
	} = http.HandlerFunc(bump)
	h.ServeHTTP(nil, nil)
	return "a"
}

//lean:ensures result == true
func PrintH1(a H1) bool {
	h := hits
	fmt.Println(a)
	return h == hits
}

// i1: a mutex locked twice through an interface: a fatal deadlock.
type I1 int

func (a I1) String() string {
	var m interface{ Lock() } = &sync.Mutex{}
	m.Lock()
	m.Lock()
	return "a"
}

//lean:ensures true
func PrintI1(a I1) { fmt.Println(a) }

// i2: a process.
type I2 int

func (a I2) String() string {
	var c interface{ Run() error } = &exec.Cmd{Path: "/bin/true"}
	c.Run()
	return "a"
}

//lean:ensures true
func PrintI2(a I2) { fmt.Println(a) }

// i3: a WaitGroup that waits forever.
type I3 int

func (a I3) String() string {
	var w interface {
		Add(int)
		Wait()
	} = &sync.WaitGroup{}
	w.Add(1)
	w.Wait()
	return "a"
}

//lean:ensures true
func PrintI3(a I3) { fmt.Println(a) }

// i5: new of a mutex.
type I5 int

func (a I5) String() string {
	m := new(sync.Mutex)
	var l interface{ Lock() } = m
	l.Lock()
	l.Lock()
	return "a"
}

//lean:ensures true
func PrintI5(a I5) { fmt.Println(a) }

// A function value given to a helper as an expvar.Func, whose String fmt
// calls: it runs count.
func showFunc(f expvar.Func) string { return fmt.Sprint(f) }

type Fv int

func (a Fv) String() string { return showFunc(count) }

//lean:ensures true
func PrintFv(a Fv) { fmt.Println(a) }

// A slice of handlers made from a function.
type Hs int

func (a Hs) String() string {
	hs := []http.HandlerFunc{bump}
	return fmt.Sprint(len(hs))
}

//lean:ensures true
func PrintHs(a Hs) { fmt.Println(a) }

// An interface method other than Error: a value of the standard library
// can implement it.
type Sizer interface{ Len() int }

type Ifc struct{ S Sizer }

func (a Ifc) String() string { return fmt.Sprint(a.S.Len()) }

//lean:ensures true
func PrintIfc(a Ifc) { fmt.Println(a) }

// A variable of a type of the standard library with methods.
type I6 int

func (a I6) String() string {
	var m sync.Mutex
	m.Lock()
	m.Lock()
	return "a"
}

//lean:ensures true
func PrintI6(a I6) { fmt.Println(a) }
