// Package trustedkeepok has //lean:trusted functions that write a parameter
// and do not keep one (issues #911, #912): each one is accepted.
package trustedkeepok

import (
	"encoding/json"
	"fmt"
	"io"
	"slices"
	"sort"
	"strconv"
)

// Code is an error with no memory in it: a function that writes a parameter can
// return an error in a program with only such types (issue #912).
type Code struct{ N int }

func (c Code) Error() string { return strconv.Itoa(c.N) }

type T struct {
	X []int
	N int
}

//lean:trusted
func Unmarshal(b []byte, p *T) error { return json.Unmarshal(b, p) }

//lean:trusted
func Fill(b []byte) error { return fill(b) }

//lean:trusted
func fill(b []byte) error {
	func() { b[0] = 1 }()
	if len(b) > 3 {
		return io.EOF
	}
	return fmt.Errorf("short: %d", len(b))
}

//lean:trusted
func Clone(p *T, s []int) { func(x []int) { p.X = slices.Clone(x) }(s) }

//lean:trusted
func Number(p *T, s []int) { func(x []int) { p.N = x[0] }(s) }

//lean:trusted
func Order(a [][]int) { sort.Slice(a, func(i, j int) bool { return len(a[i]) < len(a[j]) }) }

//lean:trusted
func Swap(a [][]int) { a[0], a[1] = a[1], a[0] }

//lean:trusted
func Round(p *T, s []int) {
	b, _ := json.Marshal(s)
	json.Unmarshal(b, &p.X)
}

// Local puts the parameter only in memory that ends with the call.
//
//lean:trusted
func Local(p *T, s []int) {
	func(x []int) {
		m := make([][]int, 1)
		m[0] = x
		p.N = len(m[0])
	}(s)
}

// Each calls a function that keeps nothing.
//
//lean:trusted
func Each(f func([]int), s []int) { f(s) }

//lean:trusted
func Count(p *T, s []int) { Each(func(x []int) { p.N += len(x) }, s) }

//lean:trusted
func Twice(f func([]int), s []int) { Each(f, s); Each(f, s) }

//lean:trusted
func CountTwice(p *T, s []int) { Twice(func(x []int) { p.N += len(x) }, s) }
