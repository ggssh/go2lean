// Package dephook reads an input in a function literal of a variable.
package dephook

import "math/rand"

var hook = func() int { return rand.Int() }

func Hook() int { return hook() }
