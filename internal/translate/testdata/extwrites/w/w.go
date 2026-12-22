// Package w writes the variables of package a in the ways that the model
// of a must see (issue #721).
package w

import (
	"fmt"

	"example.com/extwrites/a"
)

func init() { a.Limit = 20 }

// Bump is not verified, so it is not translated: it still writes.
func Bump() {
	a.Count++
	p := &a.Ptrd
	*p = 2
	a.Box.Inc()
	f := a.Box2.Inc
	f()
	a.Rec.N = 5
	copy(a.Arr[:], []int{1})
	for a.Ranged = range 3 {
	}
	fmt.Println(a.Bag, a.ErrP, a.Cfg, a.Errs, a.ErrNone)
	fmt.Println(len(a.Table), a.ErrX.Error(), a.Name)
}
