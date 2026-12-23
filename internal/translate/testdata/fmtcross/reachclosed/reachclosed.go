// Package reachclosed gives depshow values of types that depshow does not see, and
// from which fmt reaches a method of depshow (issue #822).
package reachclosed

import "example.com/fmtcross/depshow"

type Field struct{ V depshow.A }

func (Field) Foo() int { return 1 }

type Ptr struct{ V depshow.A }

func (*Ptr) Foo() int { return 1 }

type Elems struct{ V []*depshow.A }

func (Elems) Foo() int { return 1 }

type Err struct{ V depshow.GS }

func (Err) Error() string { return "err" }

type Key struct{ V map[depshow.GS]int }

func (Key) Error() string { return "key" }

type Gen[T any] struct{ V T }

func (Gen[T]) Error() string { return "gen" }

// Own has a String that depshow does not see, in a slice, which has no method.
type Own struct{}

var n int

func (Own) String() string { n++; return "own" }

//lean:ensures result == 0
func Run() int {
	before := depshow.Count()
	depshow.Show(Field{})
	depshow.Show(&Ptr{})
	depshow.Show(Elems{V: []*depshow.A{{}}})
	depshow.ShowErr(Err{})
	depshow.ShowErr(Key{V: map[depshow.GS]int{{}: 1}})
	depshow.ShowErr(Gen[depshow.GS]{})
	depshow.ShowAny([]Own{{}})
	return depshow.Count() - before
}
