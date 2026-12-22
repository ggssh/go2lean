// Package tuples has functions with several results, one of a type whose
// String method has an effect, and a trusted String method that prints such
// results (issue #808).
package tuples

import "fmt"

var n int

// X has a String method with an effect.
type X int

func (x X) String() string { n++; return "x" }

// Pair has two results.
//
//lean:ensures true
func Pair() (X, int) { return 1, 2 }

// W prints the results of parts, which hold an error.
type W struct{ Err error }

func (w W) parts() (error, int) { return w.Err, 1 }

//lean:trusted
func (w W) String() string { return fmt.Sprint(w.parts()) }
