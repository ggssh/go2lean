// What still translates: a pure String, a number and a call with no
// interface parameter, given to package a.
package ok

import "example.com/fmtcross/a"

type Pure struct{ X int }

func (Pure) String() string { return "pure" }

//lean:ensures result == 4
func Run(p Pure) int {
	a.ShowAny(p)
	a.Show(p)
	a.ShowAny(3)
	return a.Twice(2)
}
