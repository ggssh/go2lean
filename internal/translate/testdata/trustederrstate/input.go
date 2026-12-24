// Package trustederrstate has //lean:trusted functions that give back a value
// whose methods the model has no effect for (issue #905), and ones that run code
// of the program after they return (issues #906, #908). Each one is an error.
package trustederrstate

import (
	"errors"
	"io"
	"net/http"
)

var N int

func Inc() { N++ }

type E[T any] struct{ X T }

func (E[T]) Error() string { return "" }

func (E[T]) Is(error) bool { N++; return false }

//lean:trusted
func Mk() error { return E[int]{} }

//lean:trusted
func Pair() (int, error) { return 1, E[int]{} }

type Box struct{ Err error }

//lean:trusted
func Set(b *Box) { b.Err = E[int]{} }

func Use() bool { return errors.Is(Mk(), io.EOF) }

type W struct{ n int }

func (W) Write(b []byte) (int, error) { N++; return len(b), nil }

//lean:trusted
func Writer() io.Writer { return W{} }

type R struct{ n int }

func (R) RoundTrip(*http.Request) (*http.Response, error) { N++; return nil, io.EOF }

//lean:trusted
func Transport() { http.DefaultTransport = R{} }

//lean:trusted
func Client() { http.DefaultClient.Transport = R{} }

//lean:trusted
func Alias() {
	c := http.DefaultClient
	func() { c.Transport = R{} }()
}

//lean:trusted
func Star() { *http.DefaultClient = http.Client{Transport: R{}} }

//lean:trusted
func Address() {
	p := &http.DefaultTransport
	*p = R{}
}
