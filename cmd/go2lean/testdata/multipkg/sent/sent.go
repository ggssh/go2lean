// Package sent has a sentinel error, which package usesent uses
// (issue #146).
package sent

import "errors"

// ErrEmpty is a sentinel error.
var ErrEmpty = errors.New("sent: empty")

// Check gives ErrEmpty for an empty string.
//
//lean:ensures (s == "") == (result == ErrEmpty)
func Check(s string) error {
	if s == "" {
		return ErrEmpty
	}
	return nil
}
