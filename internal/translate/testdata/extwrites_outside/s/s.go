// Package s is outside the module example.com/extwrites, and
// extwrites/linked is a symlink to it (issue #740).
package s

import "example.com/extwrites/a"

func init() { a.Linked = 2 }
