// Package anon prints structs with no name of another package (issue #819).
// Hid, Pure and EmbP are not in the errors.
package anon

import (
	"fmt"

	"example.com/fmtcross/depanon"
)

//lean:ensures result == 0
func Run() int {
	before := depanon.Count()
	fmt.Println(depanon.Field())
	fmt.Println(depanon.Prom())
	fmt.Println(depanon.Unex())
	fmt.Println(depanon.Ptr())
	fmt.Println(depanon.PtrS())
	fmt.Println(depanon.Range())
	fmt.Println(depanon.Clos())
	fmt.Println(depanon.Gen())
	fmt.Println(depanon.Emb())
	fmt.Println(depanon.Pair())
	fmt.Println(depanon.In())
	return depanon.Count() - before
}

//lean:ensures true
func OK() {
	fmt.Println(depanon.Hid())
	fmt.Println(depanon.Pure())
	fmt.Println(depanon.EmbP())
}
