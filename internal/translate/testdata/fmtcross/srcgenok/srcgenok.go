// Package srcgenok gives a value whose String method has an effect to generic
// functions of another package that only move it (issue #930).
package srcgenok

import (
	"example.com/fmtcross/depgenok"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// ok_g_first

//lean:requires N == 0
//lean:ensures result == 0
func RunOkGFirst() int {
	_ = depgenok.FOkGFirst([]BadS{{1}})
	return N
}

// ok_g_count

//lean:requires N == 0
//lean:ensures result == 0
func RunOkGCount() int {
	_ = depgenok.FOkGCount([]BadS{{1}}, BadS{1})
	return N
}
