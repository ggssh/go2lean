// Package iosync has output, exit, environment, flags, time and mutexes, for
// go2lean issue #59. The model does not know what a function writes, what
// the environment holds, or what the time is: a proof is about what the
// function returns.
package iosync

import (
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"sync"
	"time"
)

// mu guards Clamp. A mutex has no state in the model: the proof does not
// find a second Lock of a locked mutex (//lean:system finds it).
var mu sync.Mutex

// Clamp gives x, or the nearest of lo and hi.
//
//lean:requires lo <= hi
//lean:ensures lo <= result && result <= hi
//lean:ensures x < lo ==> result == lo
//lean:ensures lo <= x && x <= hi ==> result == x
func Clamp(x, lo, hi int) int {
	mu.Lock()
	defer mu.Unlock()
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// Counter is a count that a mutex guards. Another goroutine can hold the
// same *Counter and change the count between an Unlock and the next Lock,
// so a Lock of c.mu gives *c a value that the model does not know (issue
// #147): a contract can relate what the method reads and writes in its
// critical section, but not the count at the call to the count after it.
type Counter struct {
	mu sync.Mutex
	n  int
}

// Inc adds one. c.n == lean_old(c.n) + 1 is false in Go: another goroutine
// can add one too between the call and the Lock.
//
//lean:requires c != nil
//lean:ensures c != nil
func (c *Counter) Inc() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.n++
}

// Value gives the count.
//
//lean:requires c != nil
//lean:ensures result == c.n
func (c *Counter) Value() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.n
}

// Stats counts hits and misses, with a read-write mutex.
type Stats struct {
	mu     sync.RWMutex
	hits   int
	misses int
}

// Hit counts a hit. As for Counter.Inc, the counts after the Lock are not
// the counts at the call.
//
//lean:requires s != nil
//lean:ensures s != nil
func (s *Stats) Hit() {
	s.mu.Lock()
	s.hits++
	s.mu.Unlock()
}

// Total gives the hits and the misses that it reads under the lock: the
// counts of *s when it returns, which the RLock made unknown.
//
//lean:requires s != nil
//lean:ensures 0 <= s.hits && s.hits < 1000000 && 0 <= s.misses && s.misses < 1000000 ==> result == s.hits + s.misses
func (s *Stats) Total() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.hits + s.misses
}

// Report writes each value on a line to w, and a total. The proof does not
// depend on the text.
//
//lean:ensures result == len(xs)
//lean:may_panic
func Report(w io.Writer, xs []int) int {
	n := 0
	//lean:invariant n == iterations()
	for _, x := range xs {
		fmt.Fprintf(w, "value %d\n", x)
		n++
	}
	fmt.Fprintln(w, "total", n)
	w.Write([]byte("done\n"))
	return n
}

// ReportErr writes the report to the standard error.
//
//lean:ensures result == len(xs)
//lean:may_panic
func ReportErr(xs []int) int {
	fmt.Fprint(os.Stderr, "report: ")
	return Report(os.Stderr, xs)
}

// Show prints to the standard output and the log.
//
//lean:requires x < 1000000000
//lean:ensures result == x + 1
//lean:may_panic
func Show(x int) int {
	fmt.Println("x is", x)
	fmt.Printf("x+1 is %d\n", x+1)
	fmt.Print("show\n")
	log.Printf("show %d", x)
	log.Println("shown", x)
	log.Print("done")
	return x + 1
}

// Copy copies r to w.
//
//lean:ensures true
//lean:may_panic
func Copy(w io.Writer, r io.Reader) {
	io.Copy(w, r)
}

// Echo copies the standard input to the standard output.
//
//lean:ensures true
//lean:may_panic
func Echo() {
	io.Copy(os.Stdout, os.Stdin)
}

// ExitOn ends the program with a code if n is 1234567. The contract permits
// the exit with may_panic: the result is n if the function returns.
//
//lean:may_panic
//lean:ensures result == n
func ExitOn(n int) int {
	if n == 1234567 {
		fmt.Fprintln(os.Stderr, "unlucky")
		os.Exit(2)
	}
	return n
}

// FatalOn is ExitOn with log.Fatalf.
//
//lean:may_panic
//lean:requires n < 1000000000
//lean:ensures result == n + 1
func FatalOn(n int) int {
	if n == 7654321 {
		log.Fatalf("unlucky %d", n)
	}
	return n + 1
}

// ExitCode ends the program with the status code if the code is not 0, as a
// command does. The differential test runs the calls that end the process in
// a child process, so it compares the status of the process with the code of
// the model (modulo 256: the operating system keeps the low 8 bits).
//
//lean:may_panic
//lean:ensures result == 0
func ExitCode(code int) int {
	if code != 0 {
		os.Exit(code)
	}
	return code
}

// FatalIfNegative ends the program with log.Fatalf (status 1) if n is
// negative.
//
//lean:may_panic
//lean:ensures result >= 0 && result == n
func FatalIfNegative(n int) int {
	if n < 0 {
		log.Fatalf("negative: %d", n)
	}
	return n
}

// Getenv gives the value of an environment variable, or def if it is empty.
//
//lean:ensures len(result) > 0 || len(def) == 0
func Getenv(key, def string) string {
	v := os.Getenv(key)
	if v == "" {
		return def
	}
	return v
}

// Configure reads the flags. The model does not know their values, and
// flag.Parse can exit the program (-h, or a bad argument).
//
//lean:may_panic
//lean:ensures true
func Configure(w io.Writer) int {
	verbose := flag.Bool("verbose", false, "print more")
	count := flag.Int("count", 1, "how many")
	name := flag.String("name", "world", "who")
	start := time.Now()
	flag.Parse()
	_ = start
	if *verbose {
		fmt.Fprintln(w, "hello", *name)
	}
	return *count
}
