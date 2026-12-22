// Package fmtlocgen prints values of types that are local to a generic function
// (issue #844). The type has no type parameter of its own, but a method that it
// gets from G has the one of the function, so only an instance of it
// implements the interface. Pure and Hid are not in the errors.
package fmtlocgen

import "fmt"

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type S struct{}

func (S) GoString() string { N++; return "s" }

type P struct{}

func (P) String() string { return "p" }

type G[T any] struct{}

func (G[T]) Get() (r T) { return }

type GPure[T any] struct{}

func (GPure[T]) Pure() (r T) { return }

type GHid[T any] struct{}

func (GHid[T]) Hid() (r T) { return }

type GErr[T any] struct{}

func (GErr[T]) Error() (r T) { return }

type (
	IGet  interface{ Get() int }
	IPure interface{ Pure() int }
	IHid  interface{ Hid() int }
)

//lean:trusted
func mk[T any]() any {
	type L struct {
		G[T]
		V A
	}
	return L{}
}

//lean:trusted
func mkPure[T any]() any {
	type L struct {
		GPure[T]
		V P
	}
	return L{}
}

//lean:trusted
func mkHid[T any]() any {
	type L struct {
		GHid[T]
		v A
	}
	return L{}
}

//lean:trusted
func mkErr[T any]() any {
	type L struct {
		GErr[T]
		V S
	}
	return L{}
}

//lean:trusted
func Get() IGet { return mk[int]().(IGet) }

//lean:trusted
func Err() error { return mkErr[string]().(error) }

//lean:trusted
func Pure() IPure { return mkPure[int]().(IPure) }

//lean:trusted
func Hid() IHid { return mkHid[int]().(IHid) }

//lean:ensures result == old(N)
func Run() int {
	fmt.Println(Get())
	fmt.Printf("%#v", Err())
	return N
}

//lean:ensures true
func OK() {
	fmt.Println(Pure())
	fmt.Println(Hid())
}
