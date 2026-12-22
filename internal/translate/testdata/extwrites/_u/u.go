// Package u is in a directory that starts with _ (issue #740).
package u

import "example.com/extwrites/a"

func init() { a.Under = 2 }
