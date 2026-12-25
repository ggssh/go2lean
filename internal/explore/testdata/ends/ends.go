// Package ends has programs with no check of their own: the differential test
// of concurrent programs (internal/diff, systems.go) compares the variables at
// the end of each one with the model.
package ends

import (
	"maps"
	"slices"
	"sync"
)

type pt struct {
	x, y int
	tags [2]string
}

type kind uint8

const (
	ka kind = iota
	kb
	kc
)

func two(a int) (r int, ok bool) {
	if a > 2 {
		return a * 2, true
	}
	r = a
	ok = a == 1
	return
}

func pass(p pt) pt {
	p.x++
	return p
}

//lean:system
func Calls() {
	a, ok := two(3)
	b, ok2 := two(1)
	_, ok3 := two(0)
	p := pt{x: 1, tags: [2]string{"a", "b"}}
	q := pass(p)
	q.tags[1] = "c"
	eq := p == q
	eq2 := p.tags[0] == q.tags[0]
	k := kc
	k = kc - k
	r := pt{3, 4, [2]string{}}
	r, p = p, r
	_, _, _, _, _, _, _ = a, ok, b, ok2, ok3, eq, eq2
}

//lean:system
func Containers() {
	m := map[string][]int{}
	m["a"] = append(m["a"], 1)
	m["a"] = append(m["a"], 2)
	m["b"] = append(m["b"], 3)
	m["a"][0] = 7
	s := []pt{{x: 1}, {y: 2}}
	s[1].x += 5
	s[0].tags[1] = "z"
	t := slices.Clone(s)
	t[0].x = 100
	m["c"] = nil
	f := map[string]int{"a": 1, "b": 2}
	n := maps.Clone(f)
	n["c"] = 3
	delete(n, "b")
	g := [2][2]int{{1, 2}, {3, 4}}
	h := g
	h[1][0]++
	xs := []int{1, 2, 3}
	xs = append(xs, xs[0], len(xs))
	xs = xs[1:]
	var e []int
	e = append(e, 4)
	e = e[:0]
	mm := map[int]map[int]int{1: {2: 3}}
	mm[1][5]++
	mm[0] = map[int]int{}
	v, ok := mm[9]
	bm := map[bool]int{true: 1, false: 2}
	im := map[int8]string{-3: "x", 5: "y", 0: "w"}
	_, _, _ = v, ok, h
	_ = bm
	_ = im
}

//lean:system
func LoopGo() {
	ch := make(chan int, 3)
	var wg sync.WaitGroup
	for i := 0; i < 3; i++ {
		wg.Add(1)
		go func(j int) {
			defer wg.Done()
			ch <- i*10 + j
		}(i + 1)
	}
	wg.Wait()
	close(ch)
	sum := 0
	for v := range ch {
		sum += v
	}
	z, ok := <-ch
	_, _ = z, ok
}

//lean:system
func SelLoop() {
	a, b := make(chan int), make(chan int, 1)
	var nilc chan int
	done := make(chan struct{})
	go func() {
		a <- 1
		b <- 2
		close(done)
	}()
	got, order := 0, 0
	for got < 2 {
		select {
		case v := <-a:
			got++
			order = order*10 + v
		case v, ok := <-b:
			if !ok {
				break
			}
			got++
			order = order*10 + v
			continue
		case <-nilc:
			panic("nil")
		case nilc <- 1:
			panic("nil")
		}
		if got == 5 {
			break
		}
	}
	<-done
}

//lean:system
func Ptrs() {
	x, y := 1, 2
	p := &x
	q := p
	*q += 4
	same := p == q
	p = &y
	*p--
	diff := p == q
	var np *int
	isnil := np == nil
	_, _, _ = same, diff, isnil
	{
		x := 5
		x++
	}
	if x := y; x > 0 {
		y = x + 10
	} else if x < -5 {
		y = 3
	}
	xx := x
	_ = xx
}

//lean:system
func Mix() {
	var mu sync.Mutex
	n := 0
	var wg sync.WaitGroup
	wg.Add(2)
	for range 2 {
		go func() {
			defer wg.Done()
			mu.Lock()
			defer mu.Unlock()
			n = n*2 + 1
		}()
	}
	mu.Lock()
	seen := n
	mu.Unlock()
	wg.Wait()
	last := n
	_, _ = seen, last
}

// Upd can lose an update: n has more than one value at the end.
//
//lean:system
func Upd() {
	n := 0
	var mu sync.Mutex
	d := make(chan bool, 2)
	for i := range 2 {
		go func() {
			mu.Lock()
			t := n
			mu.Unlock()
			mu.Lock()
			n = t + 1 + i
			mu.Unlock()
			d <- true
		}()
	}
	b, c := <-d, <-d
	r := n
	_, _, _ = b, c, r
}

// Early returns before all the variables have a value.
//
//lean:system
func Early() {
	a := make(chan int, 1)
	a <- 1
	x := 1
	select {
	case v := <-a:
		x := v + 1
		if x > 1 {
			return
		}
	}
	y := x
	_ = y
}
