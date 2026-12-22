// Package tw is in a testdata directory, which go build ./... leaves out,
// but a package can import it by its path (issue #740).
package tw

import "example.com/extwrites/a"

func init() { a.Hidden = 2 }
