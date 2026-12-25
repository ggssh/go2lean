// Package inoutexprreject calls functions that write an argument in an expression
// where the model cannot make the call before the statement.
package inoutexprreject

import (
	"os"
	"sync"
)

type Stack struct {
	items []int
	n     int
}

func (s *Stack) Pop() int {
	s.n--
	if len(s.items) == 0 {
		return -1
	}
	return s.items[0]
}

func (s *Stack) Len() int { return len(s.items) }

func bump(p *int) int {
	*p++
	return *p
}

func set(xs []int, v int) int {
	if len(xs) > 0 {
		xs[0] = v
	}
	return v
}

func double(x int) int { return x * 2 }

func And(a bool) (bool, int) {
	s := Stack{}
	b := a && s.Pop() > 0
	return b, s.n
}

func Or(a bool) int {
	s := Stack{}
	if a || s.Pop() > 0 {
		return s.n
	}
	return 1
}

func Loop() int {
	s := Stack{n: 3}
	//lean:decreases 0
	for s.Pop() > 0 {
	}
	return s.n
}

func Case(k int) int {
	s := Stack{}
	switch {
	case k > 0:
	case s.Pop() > 0:
		return 1
	}
	return s.n
}

func Self(k int) int {
	x := k
	return x + bump(&x)
}

func Op(k int) int {
	x := k
	x += bump(&x)
	return x
}

func Twice() int {
	s := Stack{}
	return s.Pop() - s.Pop()*2
}

func Beside(xs []int) int {
	ys := xs
	return ys[0] + set(xs, 1)
}

func Target(xs []int, k int) int {
	x := k
	if k > 0 && k < len(xs)-1 {
		xs[x] = 1 + bump(&x)
	}
	return x
}

func After(k int) int {
	x := k
	return double(k) + bump(&x)
}

func Lit() func() int {
	return func() int {
		x := 1
		return 1 + bump(&x)
	}
}

type Node struct {
	mu   sync.Mutex
	n    int
	next *Node
}

// Get locks, and writes.
func (n *Node) Get() int {
	n.mu.Lock()
	defer n.mu.Unlock()
	n.n++
	return n.n
}

func (n *Node) Both() int {
	return n.n + n.Get()
}

type Pair struct{ a, b int }

// Alias reads the variable that p points to.
func Alias(k int) int {
	x := Pair{a: k}
	p := &x.a
	return x.a + bump(p)
}

// Closure reads the variable that the literal changes.
func Closure(k int) int {
	x := k
	inc := func(d int) int {
		x += d
		return x
	}
	return x + inc(2)
}

// Array: ys is a part of the array x.
func Array(k int) int {
	x := [2]int{k, 1}
	return x[0] + set(x[:], 5)
}

func Rec(p *int, n int) int {
	if n <= 0 {
		return *p
	}
	*p++
	return 1 + Rec(p, n-1)
}

type Shared struct {
	mu   sync.Mutex
	m    map[int]int
	xs   []int
	n    int
	next *Shared
}

// The functions after this lock, and also write in another way.
func (s *Shared) Delete() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	delete(s.m, 1)
	return s.n
}

func (s *Shared) Append() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return len(append(s.xs, 1))
}

func (s *Shared) Call() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return set(s.xs, 2)
}

func (s *Shared) Move() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return bump(&s.n)
}

func UseDelete(s *Shared) int { return len(s.m) + s.Delete() }
func UseAppend(s *Shared) int { return len(s.xs) + s.Append() }
func UseCall(s *Shared) int   { return len(s.xs) + s.Call() }
func UseMove(s *Shared) int   { return s.n + s.Move() }

// ex can exit, so a call after it must stay after it.
func ex(k int) int {
	if k > 5 {
		os.Exit(3)
	}
	return 0
}

func TargetIndex(k int) int {
	x := k
	a := [2]int{}
	a[ex(k)] = 1 + bump(&x)
	return a[0]
}

func TargetKey(k int) int {
	x := k
	m := map[int]int{}
	m[ex(k)] = 1 + bump(&x)
	return m[0]
}

func Targets(k int) int {
	x, b := k, 0
	a := [2]int{}
	a[ex(k)], b = 1+bump(&x), 2
	return a[0] + b
}

// TargetConv has no call before bump, so only the use of s is an error.
func TargetConv(k int) int {
	x := k
	s := []int{1}
	a := [2]int{}
	a[int(int8(len(s)))] = 1 + bump(&x)
	return a[1]
}

type I struct{ n int }

func (i *I) inc() int {
	i.n++
	return i.n
}

// Recv: the receiver is &c, and c holds no memory itself.
func Recv(k int) int {
	c := I{k}
	return c.n + c.inc()
}
