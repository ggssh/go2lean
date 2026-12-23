// Package trustednode has //lean:trusted functions that write a node of the
// heap through a pointer whose type is not *Node: the frame does not say that
// the node is the same (issue #891). Read keeps it. The last
// functions give an error back: it has no memory of a parameter (issue #909).
package trustednode

import (
	"encoding/json"
	"errors"
	"unsafe"
)

//lean:heap
type Node struct {
	X    int
	Y    []int
	Next *Node
}

//lean:trusted
func Convert(p *Node) { type other Node; (*other)(p).X = 7 }

//lean:trusted
func Named(p *Node) { type P *Node; var q P = p; q.X = 7 }

//lean:trusted
func Embedded(p *Node) { x := struct{ *Node }{p}; x.X = 7 }

//lean:trusted
func Slice(p *Node) { unsafe.Slice(p, 1)[0].X = 7 }

//lean:trusted
func Clear(p *Node) { clear(unsafe.Slice(p, 1)) }

//lean:trusted
func Pointer(p *Node) { *(*int)(unsafe.Pointer(p)) = 7 }

//lean:trusted
func Near(p *Node) { *(*int)(unsafe.Add(unsafe.Pointer(&p.Next), -32)) = 7 }

func set[T any](p *T) { var z T; *p = z }

//lean:trusted
func Generic(p *Node) { set(p) }

//lean:trusted
func Decode(p *Node) { json.Unmarshal([]byte(`{"X": 7}`), p) }

//lean:trusted
func Elem(p *Node) { *(*int)(unsafe.Pointer(uintptr(unsafe.Pointer(&p.Y[0])))) = 7 }

//lean:trusted
func Read(p *Node) int { q := p.Next; return p.X + q.X }

//lean:trusted
func Joins(s []error) error { return errors.Join(s...) }

type P struct{ X int }

// code is an error with no memory.
type code struct{ N int }

func (code) Error() string { return "" }

// Load writes p. No error type of the package can hold p.
//
//lean:trusted
func Load(b []byte, p *P) error { return json.Unmarshal(b, p) }

//lean:requires p != nil
//lean:ensures result == old(p.X)
func Run(p *Node) int {
	Convert(p)
	return p.X
}
