// Package trustdyn gives a value of another package to an interface of its own,
// in a //lean:trusted body: the method writes the slice (issue #892).
package trustdyn

import "example.com/fmtcross/deptrust"

type J interface{ Fill(s []int) }

type A struct{ N int }

func (A) Fill(s []int) {}

//lean:trusted
func Give(s []int) { Call(deptrust.D{X: 1}, s) }

//lean:trusted
func Call(x J, s []int) { x.Fill(s) }

type K interface{ Get(s []int) }

func (A) Get(s []int) {}

//lean:trusted
func Read(x K, s []int) { x.Get(s) }

type list []int

//lean:trusted
func (l list) MarshalText() ([]byte, error) { l[0] = 2; return nil, nil }

//lean:trusted
func Show(l list) { deptrust.Show(l) }

// Node is in the heap.
//
//lean:heap
type Node struct{ X int }

//lean:trusted
func Set(p *Node) { deptrust.Set(p) }

//lean:trusted
func Clear(p *Node) { deptrust.Box[Node]{P: p}.Clear() }

//lean:ensures true
func Run() int {
	s := []int{1}
	Call(A{1}, s)
	return s[0]
}
