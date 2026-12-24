// Package depgenok has generic functions that only move their argument.
package depgenok

import ()

// ok_g_first

func FOkGFirst[T any](v []T) T { return v[0] }

// ok_g_count

func FOkGCount[T comparable](xs []T, v T) int {
	n := 0
	for _, x := range xs {
		if x == v {
			n++
		}
	}
	return n
}
