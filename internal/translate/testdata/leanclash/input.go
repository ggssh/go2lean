package p

// Go names that the generated Lean uses without a namespace (issues #390,
// #549): get and modify of the state monad, Int64 (the type of an int), and
// errorsNew (the model of errors.New). The model writes them with a prime, so
// a Go declaration cannot hide the Lean name, and a Go int stays an Int64.

import "errors"

type Int64 int8

var trace []int

func get(n int, err error) error {
	trace = append(trace, n)
	return err
}

func modify(n int) { trace = append(trace, n) }

func errorsNew(s string) error { return errors.New(s) }

func Use(x int, y Int64) error {
	modify(x)
	return get(x+100, errorsNew("e"))
}

// A parameter, a local and a type parameter with such a name, and a binder
// of the model (s0) with the name of a parameter.
func Param(max int, min int) int { return max + min }

func Local(x int) int {
	get := x + 1
	return get
}

func Generic[Int any](v Int) Int { return v }

type T struct{ za int }

func (t *T) Set(s0 int) { t.za = s0 }

func (t *T) get() int { return t.za }
