package mapcallbacks

import "maps"

// Compare values even when keys agree, including distinct signed remainders.
func SameRemainders(a, b map[int]int) bool {
	return maps.EqualFunc(a, b, func(x, y int) bool { return x%3 == y%3 })
}

// Observe all surviving bindings after deleting by both key and value.
func KeepDifferent(m map[int]int) map[int]int {
	maps.DeleteFunc(m, func(k, v int) bool { return k == v })
	return m
}

// Empty and nil maps have the same contents.
func Empty(m map[int]int) bool {
	return maps.Equal(m, map[int]int{})
}
