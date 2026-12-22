// Package usesent uses the sentinel of package sent (issue #146): the
// identity of the sentinel is the same in both models, so the proofs go
// through.
package usesent

import (
	"errors"

	"example.com/multipkg/deep/errdir"
	"example.com/multipkg/sent"
)

// IsEmpty is errors.Is with a sentinel of another package.
//
//lean:ensures result == errors.Is(err, sent.ErrEmpty)
func IsEmpty(err error) bool { return errors.Is(err, sent.ErrEmpty) }

// Empty compares an error of another package with its sentinel.
//
//lean:ensures result == (s == "")
func Empty(s string) bool { return sent.Check(s) == sent.ErrEmpty }

// Wrap returns the sentinel of another package.
//
//lean:ensures result == sent.ErrEmpty
func Wrap() error { return sent.ErrEmpty }

// Negative compares an error of a package in a nested directory, whose
// name is not its directory's, with its sentinel.
//
//lean:ensures result == (n < 0)
func Negative(n int) bool { return errlib.Check(n) == errlib.ErrDeep }
