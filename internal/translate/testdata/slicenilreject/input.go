// Package slicenilreject compares slices with nil where an empty slice can be
// nil or not nil, in places that cannot read an input (issue #948).
package slicenilreject

import "net"

var limits []int

// The value of a package-level variable.
var none = limits == nil

var set bool

func init() {
	set = limits == nil
}

//lean:ensures true
func Vars() bool { return none || set }

// A function literal.
//
//lean:ensures true
func Lit(a [][]int) bool {
	f := func(x []int) bool { return x == nil }
	return f(a[0])
}

// A contract.
//
//lean:ensures result == (a == nil)
func Contract(a []int) bool { return a == nil }

//lean:requires a != nil
func Param(a []int) int { return len(a) }

//lean:ensures result == nil
func Unknown(a []int) []int { return a }

type sized interface{ Empty() bool }

type box struct{ xs []int }

func (b box) Empty() bool { return b.xs != nil }

// A call through an interface.
//
//lean:ensures true
func Iface(s sized) bool { return s.Empty() }

type failure struct{ code int }

func empty(a []int) bool { return a == nil }

func (f failure) Error() string {
	if empty(make([]int, f.code)) {
		return "nil"
	}
	return "not nil"
}

// The Error method of an error of the package.
//
//lean:ensures true
func Failure(code int) error { return failure{code} }

// A function that calls itself.
//
//lean:decreases len(a)
//lean:ensures true
func Rec(a []int) bool {
	if len(a) > 0 {
		return Rec(a[1:])
	}
	return a == nil
}

// A net.IP stays an error (issue #608).
//
//lean:ensures true
func IP(ip net.IP) bool { return ip == nil }
