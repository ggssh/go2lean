// Package mapofpointers has a map of pointers: m[k] would be a second name
// for the value.
package mapofpointers

type node struct{ n int }

func F(m map[string]*node) int { return len(m) }
