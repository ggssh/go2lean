// Package trustedkeep has //lean:trusted functions that can put the memory of
// a parameter in another parameter, in another part of the same one or in a
// package-level variable (issue #911). The model does not know that the two
// share memory, so each one is an error.
package trustedkeep

import (
	"container/list"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log"
	"reflect"
	"slices"
	"sort"
	"strings"
	"sync"
	"text/template"
	"unsafe"
)

type T struct{ X []int }

//lean:trusted
func Closure(p *T, s []int) { func(x []int) { p.X = x }(s) }

//lean:trusted
func Elem(a [][]int, s []int) { func(x []int) { a[0] = x }(s) }

//lean:trusted
func Self(a [][]int) { func(x [][]int) { x[0] = x[1] }(a) }

//lean:trusted
func Deferred(p *T, s []int) { defer func(x []int) { p.X = x }(s) }

//lean:trusted
func Panic(p *T, s []int) {
	defer func() { p.X = recover().([]int) }()
	panic(s)
}

//lean:trusted
func Reflect(p *T, s []int) { reflect.ValueOf(p).Elem().Field(0).Set(reflect.ValueOf(s)) }

//lean:trusted
func List(p *T, s []int) {
	l := list.New()
	l.PushBack(s)
	p.X = l.Front().Value.([]int)
}

//lean:trusted
func Pool(p *T, s []int) {
	var c sync.Pool
	c.Put(s)
	p.X = c.Get().([]int)
}

//lean:trusted
func Map(p *T, s []int) {
	var m sync.Map
	m.Store(1, s)
	v, _ := m.Load(1)
	p.X = v.([]int)
}

//lean:trusted
func Context(p *T, s []int) {
	c := context.WithValue(context.Background(), 1, s)
	p.X = c.Value(1).([]int)
}

type Ints []int

func (Ints) Error() string { return "" }

//lean:trusted
func Wrap(p *T, s []int) {
	e := fmt.Errorf("%w", Ints(s))
	p.X = []int(errors.Unwrap(e).(Ints))
}

type U struct{ P uintptr }

//lean:trusted
func Unsafe(u *U, s []int) { u.P = uintptr(unsafe.Pointer(&s[0])) }

//lean:trusted
func Var(s []int) { func(x []int) { kept = x }(s) }

var kept []int

// Call gives s to a function that it gets, and Callback gives it one that
// keeps it.
//
//lean:trusted
func Call(f func([]int), s []int) { f(s) }

//lean:trusted
func Callback(p *T, s []int) { Call(func(x []int) { p.X = x }, s) }

//lean:trusted
func Callbacks(p *T, s []int) { call2(func(x []int) { p.X = x }, s) }

//lean:trusted
func call2(f func([]int), s []int) { Call(f, s) }

// keeper keeps s in p in each method that the library calls.
type keeper struct {
	p *T
	s []int
}

//lean:trusted
func (k keeper) keep() { func() { k.p.X = k.s }() }

//lean:trusted
func (k *keeper) UnmarshalJSON([]byte) error { k.keep(); return nil }

//lean:trusted
func (k *keeper) Scan(fmt.ScanState, rune) error { k.keep(); return nil }

//lean:trusted
func (k keeper) Write(b []byte) (int, error) { k.keep(); return len(b), nil }

//lean:trusted
func (k keeper) Len() int { k.keep(); return 0 }

//lean:trusted
func (keeper) Less(i, j int) bool { return i < j }

//lean:trusted
func (keeper) Swap(i, j int) {}

//lean:trusted
func (k keeper) Field() int { k.keep(); return 1 }

//lean:trusted
func JSON(p *T, s []int) { func(x []int) { json.Unmarshal(nil, &keeper{p, x}) }(s) }

//lean:trusted
func Scan(p *T, s []int) { func(x []int) { fmt.Sscan("1", &keeper{p, x}) }(s) }

//lean:trusted
func Print(p *T, s []int) { func(x []int) { fmt.Fprint(keeper{p, x}, "a") }(s) }

//lean:trusted
func Log(p *T, s []int) { func(x []int) { log.New(keeper{p, x}, "", 0).Print("a") }(s) }

//lean:trusted
func Sort(p *T, s []int) { func(x []int) { sort.Sort(keeper{p, x}) }(s) }

//lean:trusted
func Template(p *T, s []int) {
	func(x []int) {
		template.Must(template.New("").Parse("{{.Field}}")).Execute(io.Discard, keeper{p, x})
	}(s)
}

//lean:trusted
func Method(p *T, s []int) { func(x []int) { reflect.ValueOf(keeper{p, x}).Method(0).Call(nil) }(s) }

// The variables of the body are followed: the memory goes through them.
//
//lean:trusted
func Locals(p *T, s []int) {
	m := map[int][]int{}
	func(x []int) { m[0] = x }(s)
	func() {
		for _, x := range m {
			p.X = x
		}
	}()
}

//lean:trusted
func Pointer(p *T, s []int) {
	func(q *T) {
		var h struct{ t *T }
		h.t = q
		h.t.X = s
	}(p)
}

//lean:trusted
func Copy(a [][]int, s []int) { func(x []int) { copy(a, [][]int{x}) }(s) }

//lean:trusted
func Append(p *[][]int, s []int) { func(x []int) { *p = append(*p, x) }(s) }

//lean:trusted
func Iter(p *T, s []int) {
	func(x []int) {
		for y := range slices.Values([][]int{x}) {
			p.X = y
		}
	}(s)
}

//lean:trusted
func Chan(p *T, s []int) {
	func(x []int) {
		c := make(chan []int, 1)
		c <- x
		p.X = <-c
	}(s)
}

// Less gives a function that reads a when the caller calls it.
//
//lean:trusted
func Less(a []int) func(i, j int) bool { return func(i, j int) bool { return a[i] < a[j] } }

//lean:trusted
func Join(p *T, s []string) { func(x []string) { names.names = x }(s); p.X = nil }

var names struct{ names []string }

//lean:trusted
func Upper(s string) string { return strings.ToUpper(s) }
