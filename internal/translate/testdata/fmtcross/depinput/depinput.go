// Package depinput has functions that read an input go2lean does not see.
package depinput

import "math/rand"

//lean:trusted
func Rand() int { return rand.Int() }

//lean:trusted
func Same() int { return 1 }
