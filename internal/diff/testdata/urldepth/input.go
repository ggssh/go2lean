// Package urldepth has contracts that are false for some versions of Go
// (TestURLVersions).
package urldepth

import (
	"errors"
	"net/url"
)

// Run gives 2 in Go 1.24.8 and later, where the error wraps the one of
// netip.ParseAddr, and 1 before, where there is no error.
//
//lean:ensures result == 1
func Run() int {
	_, err := url.Parse("http://[a]/")
	if err == nil {
		return 1
	}
	if errors.Unwrap(errors.Unwrap(err)) == nil {
		return 1
	}
	return 2
}

// Leaf gives 1 in each version.
//
//lean:ensures result == 1
func Leaf() int {
	_, err := url.Parse("http://[::1]:x/")
	if err == nil {
		return 2
	}
	if errors.Unwrap(errors.Unwrap(err)) == nil {
		return 1
	}
	return 2
}
