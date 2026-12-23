// Package deplocal prints values of types of other packages itself: the
// reason of each error is the one of the method of that type, from the
// translation of its package (issue #731).
package deplocal

import (
	"fmt"

	"example.com/fmtcross/iface"
	"example.com/fmtcross/pures"
	"example.com/fmtcross/typs"
)

//lean:ensures true
func Pure(c typs.Cents, e *typs.NotFound, o typs.Old) { fmt.Println(c, e, o) }

//lean:ensures true
func Counted(c typs.Counted) { fmt.Println(c) }

//lean:ensures true
func Wrap(w typs.Wrap) { fmt.Println(w) }

//lean:ensures true
func Printed(p typs.Printed) { fmt.Println(p) }

//lean:ensures true
func Boxed(b pures.Boxed[int]) { fmt.Println(b) }

//lean:ensures true
func Code(c typs.Code) { fmt.Println(c) }

//lean:ensures true
func Left(l typs.Left) { fmt.Println(l) }

//lean:ensures true
func Iface(c iface.Code) { fmt.Println(c) }
