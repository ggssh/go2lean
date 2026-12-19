// Package deferarg has a deferred call with an argument that changes after
// the defer statement. Go computes the argument at the defer statement.
package deferarg

import "sync"

// Run does not panic: the deferred call is wg.Add(0).
//
//lean:system
func Run() {
	var wg sync.WaitGroup
	k := 0
	defer wg.Add(k)
	k = -1
}
