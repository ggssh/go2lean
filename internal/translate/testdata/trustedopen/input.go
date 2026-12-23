// Package trustedopen has trusted functions that call a method of a
// parameter that can have a value of the standard library (issue #892): the
// method can write the slice.
package trustedopen

import "strings"

type J interface {
	Read(p []byte) (int, error)
}

type A struct{ n int }

func (A) Read(p []byte) (int, error) { return 0, nil }

//lean:trusted
func G(s []byte) { F(strings.NewReader("a"), s) }

//lean:trusted
func F(x J, s []byte) { x.Read(s) }

type M interface{ Sum(p []byte) int }

func (A) Sum(p []byte) int { return 0 }

//lean:trusted
func Switch(v any, s []byte) {
	switch y := v.(type) {
	case M:
		H(y, s)
	}
}

//lean:trusted
func H(x M, s []byte) { x.Sum(s) }

type K interface{ Swap(i, j int) int }

// B is the only type with this method.
type B struct{ n int }

func (B) Swap(i, j int) int { return i }

// Swap only reads s: no other value has the method.
//
//lean:trusted
func Swap(x K, s []int) int { return x.Swap(s[0], s[1]) }

type L interface{ Get(s []int) int }

func (A) Get(s []int) int { return s[0] }

// Assign puts another value in x: go2lean does not follow it.
//
//lean:trusted
func Assign(x L, s []int) { x = A{1}; x.Get(s) }

// Any gives an error that x has (issue #909).
//
//lean:trusted
func Any(x any) error { return x.(error) }

type code struct{ N int }

func (*code) Error() string { return "" }

// Code gives p back as an error (issue #909).
//
//lean:trusted
func Code(p *code) error { return p }

//lean:ensures true
func Run(s []byte) int {
	G(s)
	F(A{1}, s)
	return len(s)
}
