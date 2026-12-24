// Package trustedplaces has //lean:trusted functions that keep the parameter x
// in a place of the parameter q whose type is not the type of x (issue #911).
// Each one is an error with the reason that the function keeps x in q. In the
// functions at the end q has no place for x.
package trustedplaces

import "unsafe"

type A1 struct{ P *[1]int }

//lean:trusted
func ArrayPointer(q *A1, x []int) { func() { q.P = (*[1]int)(x) }() }

type A2 struct{ S []int }

//lean:trusted
func ArraySlice(q *A2, x *[3]int) { func() { q.S = x[:] }() }

type S3 struct {
	N int
	A [2]int
}

//lean:trusted
func FieldSlice(q *A2, x *S3) { func() { q.S = x.A[:] }() }

type A4 struct{ P *int }

//lean:trusted
func FieldPointer(q *A4, x *S3) { func() { q.P = &x.N }() }

//lean:trusted
func ElementPointer(q *A4, x []int) { func() { q.P = &x[0] }() }

type A5 struct{ C <-chan int }

//lean:trusted
func Channel(q *A5, x chan int) { func() { q.C = x }() }

type A6 struct{ M map[int]int }

//lean:trusted
func Map(q *A6, x map[int]int) { func() { q.M = x }() }

type A7 struct{ F func() int }

//lean:trusted
func Func(q *A7, x []int) { func() { q.F = func() int { return x[0] } }() }

type A8 struct{ U unsafe.Pointer }

//lean:trusted
func Unsafe(q *A8, x []int) { func() { q.U = unsafe.Pointer(&x[0]) }() }

type A9 struct{ U uintptr }

//lean:trusted
func Uintptr(q *A9, x []int) { func() { q.U = uintptr(unsafe.Pointer(&x[0])) }() }

//lean:trusted
func ParamPlace[T any](q *T, x []int) { func() { *q, _ = any(x).(T) }() }

//lean:trusted
func ParamMemory[T any](q *A2, x T) { func() { q.S, _ = any(x).([]int) }() }

//lean:trusted
func ParamElement[T any](q *A2, x []T) { func() { q.S, _ = any(x).([]int) }() }

type B1 struct{ S [2][]int }

//lean:trusted
func InArray(q *B1, x []int) { func() { q.S[1] = x }() }

//lean:trusted
func OwnArray(q *B1) { func() { q.S[1] = q.S[0] }() }

type B2 struct{ L, R *B2 }

//lean:trusted
func Tree(q *B2) { func() { q.L.L = q.R }() }

type B3 struct{ Next *B3 }

//lean:trusted
func Chain(q *B3) { func() { q.Next.Next = q }() }

type Ints []int

type B4 struct{ S Ints }

//lean:trusted
func Named(q *B4, x []int) { func() { q.S = x }() }

type B5 struct{ N int }

//lean:trusted
func NoPlace(q *B5, x []int) { func(x []int) { q.N = len(x) }(x) }

type B6 struct{ S []string }

//lean:trusted
func OtherType(q *B6, x []int) { func(x []int) { q.S = make([]string, len(x)) }(x) }
