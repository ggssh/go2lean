// Package inside has a gap inside each construct that go2lean rejects: needs
// must list the gap and not only the construct (issue #928).
package inside

import (
	"context"
	"net"
	"net/http"
	"os/exec"
	"sort"
	"strings"
	"sync"
	"time"
)

// The body of each case of a select, its channels and its values.
//
//lean:ensures true
func Select(ctx context.Context, out chan string) {
	timer := time.NewTimer(time.Second)
	select {
	case <-ctx.Done():
		net.Dial("tcp", "a")
	case out <- http.StatusText(200):
		exec.Command("true")
		break
	case t := <-timer.C:
		_ = t
	case n := <-func() chan int { exec.Command("recv"); return nil }():
		_ = n
	case func() chan int { exec.Command("send"); return nil }() <- 1:
	default:
		for {
			break
		}
		switch len(out) {
		case 1:
			break
		}
	}
}

//lean:ensures true
func Go(wg *sync.WaitGroup, host string) {
	go func(addr string) {
		defer wg.Done()
		net.Dial("tcp", addr)
	}(strings.ToTitle(host))
	go http.ListenAndServe(host, nil)
	go local(host)
}

func local(host string) {
	exec.Command(host)
}

//lean:ensures true
func Send(out chan *http.Client) {
	out <- http.DefaultClient
	<-make(chan int, len(http.StatusText(404)))
	<-func() chan int { exec.Command("recv"); return nil }()
	func() chan int { exec.Command("send"); return nil }() <- 1
}

//lean:ensures true
func Range(in chan string) {
	for s := range in {
		net.Dial("tcp", s)
	}
	for range func() chan int { exec.Command("range"); return nil }() {
	}
}

//lean:ensures true
func Defer(hosts []string) {
	for _, h := range hosts {
		defer net.Dial("tcp", h)
	}
	defer func() {
		exec.Command("done")
	}()
loop:
	for _, h := range hosts {
		http.Head(h)
		continue loop
	}
}

// A concurrent program names the library calls that it has no model for.
//
//lean:system
func System() {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	var wg sync.WaitGroup
	wg.Add(1)
	time.AfterFunc(time.Second, func() {
		time.Sleep(1)
		return
	})
	go func() {
		defer func() {
			net.Dial("tcp", "")
			wg.Done()
		}()
		select {
		case <-ctx.Done():
		case <-time.After(1):
		}
	}()
	x := 1
	switch y := http.StatusText(2); len(http.StatusText(x)) {
	case 1:
		http.StatusText(len(y))
		break
	}
	var v any
	switch v.(type) {
	case int:
		http.Head("type")
	}
loop:
	for i := 0; i < 2; i++ {
		defer func() { http.Head("defer") }()
		switch {
		case i == 1:
			break
		default:
			continue loop
		}
	}
	defer time.AfterFunc(1, nil).Stop()
	for range func(yield func() bool) {} {
		http.Head("range")
	}
	sort.Slice([]int{2, 1}, func(i, j int) bool {
		return i < j
	})
	select {
	case v = <-http.DefaultClient.Transport.(interface{ C() chan any }).C():
		http.Head("case")
	}
	m := map[int]int{1: 1}
	for range m {
		http.Head("")
	}
	go http.Get("")
	wg.Wait()
}
