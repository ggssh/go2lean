package fmtpureloopgaps

import (
	"fmt"
	"strconv"
	"strings"
)

// Shapes of the purity rule (issue #769) that no other test covers: each
// String or Error below need not end, so fmt.Println of it is rejected.

type RangeAssign struct{ N int }

// A range with = sets i back to 0 in each pass: the loop does not end.
func (t RangeAssign) String() string {
	s := 0
	for i := 0; i < t.N; i++ {
		for i = range 1 {
		}
		s++
	}
	return strconv.Itoa(s)
}

type PostOther struct{ N int }

// The post statement counts j, not i: the loop does not end.
func (t PostOther) String() string {
	j := 0
	for i := 0; i < t.N; j++ {
	}
	return strconv.Itoa(j)
}

type Float struct{ N int }

// f++ does not change f from 2^53 on: the loop does not end.
func (t Float) String() string {
	s := 0
	for f := 1e16; f < 2e16; f++ {
		s++
	}
	return strconv.Itoa(s)
}

type Down struct{ N int }

// i goes down while the condition waits for it to go up.
func (t Down) String() string {
	s := 0
	for i := 0; i < t.N; i-- {
		s++
	}
	return strconv.Itoa(s)
}

type Inner struct{ Err error }

// Promoted is an error whose Err is promoted through a pointer: the error
// it wraps is not inside the receiver, and Go code can make it a cycle.
type Promoted struct{ *Inner }

func (e Promoted) Error() string { return "p: " + e.Err.Error() }

type Chan struct{ C chan int }

// A range over a channel waits until it is closed: here, forever.
func (c Chan) String() string {
	for range c.C {
	}
	return "c"
}

type Field struct{ B strings.Builder }

// A method of a strings.Builder that is not a local writes the receiver.
func (p *Field) String() string {
	p.B.WriteString("x")
	return "f"
}

func Show(a RangeAssign, b PostOther, c Float, d Down, e Promoted, f Chan, g *Field) {
	fmt.Println(f)
	fmt.Println(g)
	fmt.Println(a)
	fmt.Println(b)
	fmt.Println(c)
	fmt.Println(d)
	fmt.Println(e)
}
