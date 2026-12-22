// Package use reads the constant variables and the sentinels of package
// lib (issue #146).
package use

import (
	"errors"

	"example.com/depvars/lib"
)

// IsEmpty is errors.Is with a sentinel of another package.
//
//lean:ensures result == errors.Is(err, lib.ErrEmpty)
func IsEmpty(err error) bool { return errors.Is(err, lib.ErrEmpty) }

// Empty compares an error of another package with its sentinel.
//
//lean:ensures result == (s == "")
func Empty(s string) bool { return lib.Check(s) == lib.ErrEmpty }

// Wrap returns the sentinel of another package.
//
//lean:ensures result == lib.ErrEmpty
func Wrap() error { return lib.ErrEmpty }

// Name reads a constant variable of another package.
//
//lean:ensures len(result) == len(lib.Name) + 1
func Name() string { return lib.Name + "!" }

// Max reads a variable that the init function of its package sets.
//
//lean:ensures result == 64
func Max() int { return lib.Max }
