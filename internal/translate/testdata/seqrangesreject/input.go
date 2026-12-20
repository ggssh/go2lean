package seqrangesreject

import (
	"maps"
	"slices"
)

// A write through the value, and of the entries of the map, are errors as in
// a loop over the value itself.
type N struct{ x int }
type T struct {
	items []*N
	m     map[string]int
}

func PtrWrite(t *T) int {
	s := 0
	for v := range slices.Values(t.items) {
		v.x = 7
		s += v.x
	}
	return s
}

func MapWrite(t *T) int {
	s := 0
	for k := range maps.Keys(t.m) {
		t.m[k+"x"] = 1
		s++
	}
	return s
}
