// Package trustkeepok gives a function that writes a parameter to a function of
// another package that only calls it (issue #906): it is accepted.
package trustkeepok

import "example.com/fmtcross/depkeep"

type T struct{ N int }

//lean:trusted
func Sum(p *T, xs []int) { depkeep.Each(xs, func(x int) { p.N += x }) }
