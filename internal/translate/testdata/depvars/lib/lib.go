// Package lib has package-level variables that package use reads
// (issue #146).
package lib

import "errors"

// ErrEmpty is a sentinel error.
var ErrEmpty = errors.New("lib: empty")

// Name is a constant of the model: no package changes it.
var Name = "lib"

// Max is set by init: a constant with its value after init.
var Max int

func init() { Max = 64 }

// Hits changes in Hit: a variable of the state of lib (issue #134).
var Hits int

// Hit counts a hit.
func Hit() { Hits++ }

// Mode is written by package w (issue #721).
var Mode = 1

// Check gives ErrEmpty for an empty string.
//
//lean:ensures (s == "") == (result == ErrEmpty)
func Check(s string) error {
	if s == "" {
		return ErrEmpty
	}
	return nil
}

var ch = make(chan int, 1)

// Cap is not a value that go2lean translates.
var Cap = cap(ch)

// ErrW is a sentinel that package w writes (issue #721).
var ErrW = errors.New("lib: w")
