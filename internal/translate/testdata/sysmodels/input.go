package sysmodels

import (
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"sync"
	"time"
)

var mu sync.Mutex

type C struct {
	mu sync.RWMutex
	n  int
}

//lean:ensures c.n == lean_old(c.n) + 1
func (c *C) Inc() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.n++
}

func (c *C) Get() int {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.n
}

//lean:ensures r == x
func Say(w io.Writer, x int) (r int) {
	fmt.Fprintf(w, "x=%d\n", x)
	fmt.Fprintln(os.Stderr, "hello", x, true)
	fmt.Println("a", x)
	fmt.Printf("%s %v\n", "b", nil)
	w.Write([]byte("hi"))
	mu.Lock()
	mu.Unlock()
	return x
}

//lean:may_panic
//lean:ensures x >= 0
func Check(x int) {
	if x < 0 {
		log.Fatalf("bad %d", x)
	}
	if x == 99 {
		os.Exit(3)
	}
}

func Env() string {
	p := flag.String("name", "d", "usage")
	n := flag.Int("n", 1, "u")
	flag.Parse()
	t := time.Now()
	_ = t
	io.Copy(os.Stdout, os.Stdin)
	return os.Getenv("HOME") + *p + fmt.Sprint(*n)
}

func Ignore(w io.Writer) {
	_, _ = fmt.Fprintln(w, "x")
	_, _ = w.Write(nil)
	log.Fatal("x")
}

func Locked(m *sync.Mutex, r *sync.RWMutex) {
	m.Lock()
	defer m.Unlock()
	r.RLock()
	r.RUnlock()
	r.Lock()
	r.Unlock()
}

func Spread(w io.Writer, xs []any) {
	fmt.Fprintln(w, xs...)
	fmt.Println(xs...)
}
