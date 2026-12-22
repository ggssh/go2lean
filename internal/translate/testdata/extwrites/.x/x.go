// Package x is in a directory that starts with . (issue #740).
package x

import "example.com/extwrites/a"

func init() { a.Dotdir = 2 }
