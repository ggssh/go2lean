// Package trustediface has //lean:trusted functions that give an interface to
// the translated code. The model of an interface is a closed sum type, and
// the body can put a value in it that no case has: here a generic struct,
// whose Foo writes N and returns 2 (issue #867).
package trustediface

import "database/sql/driver"

var N int

type I interface{ Foo() int }

type J interface {
	I
	Bar() int
}

type S struct{ X int }

func (S) Foo() int { return 1 }
func (S) Bar() int { return 1 }

type w[T any] struct{ X T }

func (w[T]) Foo() int { N++; return 2 }
func (w[T]) Bar() int { return 2 }

type Box[T any] struct{ V T }

type P2[A, B any] struct {
	X A
	Y B
}

type L struct {
	Next *L
	V    I
}

//lean:trusted
func (b Box[T]) Get() T { x, _ := any(w[int]{}).(T); return x }

//lean:trusted
func (b *Box[T]) Ptr() T { return b.V }

//lean:trusted
func Value() driver.Value { return []byte{1} }

//lean:trusted
func New() I { return w[int]{} }

//lean:trusted
func NewJ() (bool, J) { return true, w[int]{} }

//lean:trusted
func (s S) Other() I { return w[int]{} }

//lean:trusted
func Any() any { return w[int]{} }

//lean:trusted
func Slice() []I { return []I{w[int]{}} }

//lean:trusted
func Map() map[int]I { return map[int]I{1: w[int]{}} }

//lean:trusted
func Key() map[I]int { return map[I]int{w[int]{}: 1} }

//lean:trusted
func Array() [1]I { return [1]I{w[int]{}} }

//lean:trusted
func Func() func() I { return func() I { return w[int]{} } }

//lean:trusted
func Boxed() Box[I] { return Box[I]{w[int]{}} }

//lean:trusted
func Fill(n int, a []I) { a[0] = w[int]{} }

//lean:trusted
func Set(p *any) { *p = w[int]{} }

//lean:trusted
func Each(f func(I) int) int { return f(w[int]{}) }

//lean:trusted
func Second() P2[int, I] { return P2[int, I]{1, w[int]{}} }

//lean:trusted
func Both() func(I) I { return func(I) I { return w[int]{} } }

// The type is recursive, and its last field is the interface.
//
//lean:trusted
func List() *L { return &L{V: w[int]{}} }

// EachF gives an I to f, if F is a function that takes one.
//
//lean:trusted
func EachF[F any](f F) { any(f).(func(I))(w[int]{}) }

//lean:trusted
func Wrap[F any](f F) F { any(f).(func(I))(w[int]{}); return f }

//lean:trusted
func EachSl[F any](f []F) { any(f[0]).(func(I))(w[int]{}) }

func ViaF[F any](f F) { EachSl([]F{f}) }

//lean:trusted
func FillT[T any](a []T) { a[0], _ = any(w[int]{}).(T) }

//lean:trusted
func Get2[A, B any]() B { x, _ := any(w[int]{}).(B); return x }

func ViaSl[T any]() int { return len(Get[[]T]()) }

//lean:trusted
func Get[T any]() T { x, _ := any(w[int]{}).(T); return x }

//lean:trusted
func EachT[T any](f func(T)) { f(Get[T]()) }

func Via[T any]() []T { return []T{Get[T]()} }

// Kept gives back what it gets, so I is accepted for its type parameter.
func Kept[T any](x T) T { return x }

//lean:ensures result == old(N)
func Call() int {
	x := New()
	if x != nil {
		x.Foo()
	}
	return N
}

//lean:ensures true
func Instances() {
	_ = Get[I]()
	_ = Get[[]any]()
	_ = Get[func() J]()
	_ = Get[S]()
	_ = Get[error]()
	_ = Via[I]()
	_ = Via[int]()
	EachT(func(x I) {})
	_ = Box[I]{}.Get()
	_ = Box[int]{}.Get()
	b := Box[I]{}
	_ = b.Ptr()
	_ = Kept[I](S{1})
	EachF(func(x I) {})
	EachF(func() I { return S{1} })
	_ = Wrap(func(x I) {})
	EachSl([]func(I){})
	ViaF(func(x I) {})
	FillT([]I{S{1}})
	_ = Get2[int, I]()
	_ = Get2[int, int]()
	_ = ViaSl[I]()
}

type Hook[F any] struct{ F F }

//lean:trusted
func (h Hook[F]) Each() { any(h.F).(func(I))(w[int]{}) }

func Over[T any]() T {
	x := Get[T]()
	if Get[int]() == 0 {
		return x
	}
	return x
}

//lean:trusted
func Id[T any](f func(T) T) {}

//lean:ensures true
func More() {
	Hook[func(I)]{func(x I) {}}.Each()
	_ = Over[I]()
	Id(func(x I) I { return x })
	Id(func(x func(I)) func(I) { return x })
}
