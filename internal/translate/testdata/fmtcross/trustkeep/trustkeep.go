// Package trustkeep has //lean:trusted functions that keep a parameter through
// a function of another package, in a parameter or in a variable of it (issue
// #911), or write it later (issue #906).
package trustkeep

import "example.com/fmtcross/depkeep"

//lean:trusted
func Set(p *depkeep.T, s []int) { depkeep.Set(p, s) }

//lean:trusted
func Call(p *depkeep.T, s []int) { depkeep.Call(func(x []int) { p.X = x }, s) }

//lean:trusted
func Pool(s []int) { depkeep.P.Put(s) }

//lean:trusted
func Later(s []int) { depkeep.Later(func(x []int) { x[0] = 1 }, s) }
