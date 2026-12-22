// Package a has package-level variables that other packages of the module
// write (issue #721), and some that no package writes. It has no contracts,
// so gen of a alone is strict: each of those variables is an error.
package a

import "errors"

// Limit is written by the init function of package w.
var Limit = 10

// Count is written with ++ by package w.
var Count = 0

// Ptrd has its address taken by package w.
var Ptrd = 1

// Table holds memory, and package w reads it.
var Table = []int{1, 2, 3}

// Dotted is written by package dot, which imports a with a dot.
var Dotted = 5

// Box is a struct with a method with a pointer receiver, which package w
// calls on it.
var Box Counter

// Box2 has a method value taken by package w.
var Box2 Counter

// Rec has a field written by package w.
var Rec Counter

// Arr is an array that package w slices.
var Arr [3]int

// Ranged is written by a range with = in package w.
var Ranged int

// Bag is a struct with a slice, which package w reads.
var Bag = Holder{Items: []int{1}}

// Holder holds items.
type Holder struct{ Items []int }

// E is an error type with a pointer receiver.
type E struct{ N int }

func (e *E) Error() string { return "e" }

// ErrP is an error whose value is a pointer: package w can reach it.
var ErrP error = &E{N: 1}

// Cfg holds an error that is a pointer in a field (issue #741).
var Cfg = WithErr{Err: &E{N: 1}}

// WithErr is a struct with an error field.
type WithErr struct{ Err error }

// Errs holds errors that are pointers in an array (issue #741).
var Errs = [1]error{&E{N: 1}}

// ErrNone is an error with no value: it is not errors.New.
var ErrNone error

// Dotdir is written by a package in a directory that starts with .
var Dotdir = 1

// Filed is written by a file that is a symlink.
var Filed = 1

// Hidden is written by a package in a testdata directory.
var Hidden = 1

// Under is written by a package in a directory that starts with _.
var Under = 1

// Linked is written by a package in a symlinked directory.
var Linked = 1

// Counter counts.
type Counter struct{ N int }

// Inc adds one.
func (c *Counter) Inc() { c.N++ }

// Name is read by no other package: a constant.
var Name = "a"

// ErrX is a sentinel; package w calls its Error method, which does not
// write it.
var ErrX = errors.New("a: x")

// limit is unexported: no other package can name it.
var limit = 3

// Get gives the limit.
func Get() int { return Limit }

// Hello uses only the variables that no other package writes.
func Hello() string {
	if limit > 5 || ErrX == nil {
		return ""
	}
	return Name
}
