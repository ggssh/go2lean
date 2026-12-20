package p

import (
	"maps"
	"slices"
)

// Go compares the addresses: two new(int) are two pointers. The value model
// compares what they point to (#517).
func Eq() bool {
	a := []*int{new(int)}
	b := []*int{new(int)}
	return slices.Equal(a, b)
}

func Contains(p *int, a []*int) bool { return slices.Contains(a, p) }

func Index(p *int, a []*int) int { return slices.Index(a, p) }

func Compact(a []*int) []*int { return slices.Compact(a) }

type S struct{ P *int }

func InStruct(a, b []S) bool { return slices.Equal(a, b) }

type A [2]*int

func InArray(a, b []A) bool { return slices.Equal(a, b) }

func Generic[E comparable](a, b []E) bool { return slices.Equal(a, b) }

func Inst(a, b []*int) bool { return Generic(a, b) }

func InIface(a, b []any) bool { return slices.Equal(a, b) }

func Maps(a, b map[int]*int) bool { return maps.Equal(a, b) }
