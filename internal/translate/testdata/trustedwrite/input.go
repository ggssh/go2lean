// Package trustedwrite has //lean:trusted functions that can write memory in
// a parameter that is not a slice, a map or a pointer: the function gives no
// final value of it back, so each one is an error (issue #892).
package trustedwrite

import (
	"encoding/binary"
	"reflect"
)

type P struct{ S []int }

//lean:trusted
func Struct(p P) { func(s []int) { s[0] = 2 }(p.S) }

//lean:trusted
func Array(p [2][]int) { clear(p[1]) }

//lean:trusted
func Any(x any) { reflect.ValueOf(x).Index(0).SetInt(2) }

//lean:trusted
func Generic[T any](x T) { reflect.ValueOf(x).Index(0).SetInt(2) }

//lean:trusted
func Kept(p P) { kept = p.S }

var kept []int

// Std gives the slice to a function that go2lean does not know.
//
//lean:trusted
func Std(p struct{ B []byte }) { binary.Encode(p.B, binary.BigEndian, uint8(2)) }

// Open calls a method of a value that can have any type.
//
//lean:trusted
func Open(x any) { x.(J).Do() }

type J interface{ Do() }

type B struct{ X int }

func (B) Do() {}

//lean:trusted
func Method(j J) { j.Do() }

//lean:trusted
func Key(p P) {
	m := map[*int]bool{}
	m[&p.S[0]] = true
	for k := range m {
		*k = 2
	}
}

//lean:trusted
func Closure(p P) { f := func() []int { return p.S }; f()[0] = 2 }

type cell struct{ s []int }

//lean:trusted
func Pointer(p P) { y := &cell{}; x := y; x.s = p.S; y.s[0] = 2 }

//lean:trusted
func Copy(p P) { a := make([][]int, 1); copy(a, [][]int{p.S}); a[0][0] = 2 }

//lean:trusted
func CopyTo(p P) { copy(p.S, []int{2}) }
