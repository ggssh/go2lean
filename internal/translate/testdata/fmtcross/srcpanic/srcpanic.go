// Package srcpanic calls the Error of types that the model does not have,
// or gives them to code that does (issue #930). It can panic, except in the
// functions with Ok.
package srcpanic

import (
	"fmt"
	"strings"

	"example.com/fmtcross/deppanic"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// p_dep_kept

var NPDepKept int

//lean:trusted
func mkPDepKept() error { return deppanic.EPDepKept{I: 5} }

//lean:ensures true
func RunPDepKept() int {
	err := mkPDepKept()
	_ = err.Error()
	return NPDepKept
}

// p_dep_req

var NPDepReq int

//lean:trusted
func mkPDepReq() error { return deppanic.EPDepReq{I: 5} }

//lean:ensures true
func RunPDepReq() int {
	err := mkPDepReq()
	_ = err.Error()
	return NPDepReq
}

// p_dep_string

var NPDepString int

type BadIxPDepString struct{ I int }

var tPDepString = []string{"a"}

//lean:may_panic
func (e BadIxPDepString) String() string { return tPDepString[e.I] }

//lean:ensures true
func RunPDepString() int {
	_ = deppanic.TextPDepString(BadIxPDepString{5})
	return NPDepString
}

// p_give_wrap

type GPGiveWrap[T any] struct{ S []string }

func (g GPGiveWrap[T]) Error() string { return g.S[0] }

//lean:trusted
func mkPGiveWrap() error { return GPGiveWrap[int]{} }

//lean:requires N == 0
//lean:ensures result == 0
func RunPGiveWrap() int {
	err := fmt.Errorf("x: %w", mkPGiveWrap())
	_ = deppanic.TextPGiveWrap(err)
	return N
}

// p_give

type GPGive[T any] struct{ S []string }

func (g GPGive[T]) Error() string { return g.S[0] }

//lean:trusted
func mkPGive() error { return GPGive[int]{} }

//lean:requires N == 0
//lean:ensures result == 0
func RunPGive() int {
	_ = deppanic.TextPGive(mkPGive())
	return N
}

// pan_slice

type GPanSlice[T any] struct {
	S string
	N int
}

func (g GPanSlice[T]) Error() string { return g.S[g.N:] }

//lean:trusted
//lean:ensures result != nil
func mkPanSlice() error { return GPanSlice[int]{N: 1} }

//lean:ensures true
func RunPanSlice() int {
	err := mkPanSlice()
	_ = err.Error()
	return N
}

// pan_index

type GPanIndex[T any] struct{ S []string }

func (g GPanIndex[T]) Error() string { return g.S[0] }

//lean:trusted
//lean:ensures result != nil
func mkPanIndex() error { return GPanIndex[int]{} }

//lean:ensures true
func RunPanIndex() int {
	err := mkPanIndex()
	_ = err.Error()
	return N
}

// pan_array

type GPanArray[T any] struct {
	S [2]string
	N int
}

func (g GPanArray[T]) Error() string { return g.S[g.N] }

//lean:trusted
//lean:ensures result != nil
func mkPanArray() error { return GPanArray[int]{N: 5} }

//lean:ensures true
func RunPanArray() int {
	err := mkPanArray()
	_ = err.Error()
	return N
}

// pan_star

type GPanStar[T any] struct{ P *string }

func (g GPanStar[T]) Error() string { return *g.P }

//lean:trusted
//lean:ensures result != nil
func mkPanStar() error { return GPanStar[int]{} }

//lean:ensures true
func RunPanStar() int {
	err := mkPanStar()
	_ = err.Error()
	return N
}

// pan_field

type QPanField struct{ X string }

type GPanField[T any] struct{ P *QPanField }

func (g GPanField[T]) Error() string { return g.P.X }

//lean:trusted
//lean:ensures result != nil
func mkPanField() error { return GPanField[int]{} }

//lean:ensures true
func RunPanField() int {
	err := mkPanField()
	_ = err.Error()
	return N
}

// pan_embed

type QPanEmbed struct{ X string }

type GPanEmbed[T any] struct{ *QPanEmbed }

func (g GPanEmbed[T]) Error() string { return g.X }

//lean:trusted
//lean:ensures result != nil
func mkPanEmbed() error { return GPanEmbed[int]{} }

//lean:ensures true
func RunPanEmbed() int {
	err := mkPanEmbed()
	_ = err.Error()
	return N
}

// pan_embed_ptr

type QPanEmbedPtr struct{ X string }

type GPanEmbedPtr[T any] struct{ *QPanEmbedPtr }

func (g *GPanEmbedPtr[T]) Error() string { return g.X }

//lean:trusted
//lean:ensures result != nil
func mkPanEmbedPtr() error { return &GPanEmbedPtr[int]{} }

//lean:ensures true
func RunPanEmbedPtr() int {
	err := mkPanEmbedPtr()
	_ = err.Error()
	return N
}

// pan_ptrrange

type GPanPtrrange[T any] struct{ P *[2]string }

func (g GPanPtrrange[T]) Error() string {
	s := ""
	for _, x := range g.P {
		s = x
	}
	return s
}

//lean:trusted
//lean:ensures result != nil
func mkPanPtrrange() error { return GPanPtrrange[int]{} }

//lean:ensures true
func RunPanPtrrange() int {
	err := mkPanPtrrange()
	_ = err.Error()
	return N
}

// pan_assert

type GPanAssert[T any] struct{ V any }

func (g GPanAssert[T]) Error() string { return g.V.(string) }

//lean:trusted
//lean:ensures result != nil
func mkPanAssert() error { return GPanAssert[int]{} }

//lean:ensures true
func RunPanAssert() int {
	err := mkPanAssert()
	_ = err.Error()
	return N
}

// pan_div

type GPanDiv[T any] struct{ N int }

func (g GPanDiv[T]) Error() string { return string(rune(1 / g.N)) }

//lean:trusted
//lean:ensures result != nil
func mkPanDiv() error { return GPanDiv[int]{} }

//lean:ensures true
func RunPanDiv() int {
	err := mkPanDiv()
	_ = err.Error()
	return N
}

// pan_divassign

type GPanDivassign[T any] struct{ N int }

func (g GPanDivassign[T]) Error() string { x := 1; x /= g.N; return string(rune(x)) }

//lean:trusted
//lean:ensures result != nil
func mkPanDivassign() error { return GPanDivassign[int]{} }

//lean:ensures true
func RunPanDivassign() int {
	err := mkPanDivassign()
	_ = err.Error()
	return N
}

// pan_shift

type GPanShift[T any] struct{ N int }

func (g GPanShift[T]) Error() string { return string(rune(1 << g.N)) }

//lean:trusted
//lean:ensures result != nil
func mkPanShift() error { return GPanShift[int]{N: -1} }

//lean:ensures true
func RunPanShift() int {
	err := mkPanShift()
	_ = err.Error()
	return N
}

// pan_shiftassign

type GPanShiftassign[T any] struct{ N int }

func (g GPanShiftassign[T]) Error() string { x := 1; x <<= g.N; return string(rune(x)) }

//lean:trusted
//lean:ensures result != nil
func mkPanShiftassign() error { return GPanShiftassign[int]{N: -1} }

//lean:ensures true
func RunPanShiftassign() int {
	err := mkPanShiftassign()
	_ = err.Error()
	return N
}

// pan_eq

type GPanEq[T any] struct{ A, B any }

func (g GPanEq[T]) Error() string {
	if g.A == g.B {
		return "a"
	}
	return "b"
}

//lean:trusted
//lean:ensures result != nil
func mkPanEq() error { return GPanEq[int]{A: []int{}, B: []int{}} }

//lean:ensures true
func RunPanEq() int {
	err := mkPanEq()
	_ = err.Error()
	return N
}

// pan_switch

type GPanSwitch[T any] struct{ A, B any }

func (g GPanSwitch[T]) Error() string {
	switch g.A {
	case g.B:
		return "a"
	}
	return "b"
}

//lean:trusted
//lean:ensures result != nil
func mkPanSwitch() error { return GPanSwitch[int]{A: []int{}, B: []int{}} }

//lean:ensures true
func RunPanSwitch() int {
	err := mkPanSwitch()
	_ = err.Error()
	return N
}

// pan_mapkey

type GPanMapkey[T any] struct {
	M map[any]string
	A any
}

func (g GPanMapkey[T]) Error() string { return g.M[g.A] }

//lean:trusted
//lean:ensures result != nil
func mkPanMapkey() error { return GPanMapkey[int]{A: []int{}, M: map[any]string{1: "a"}} }

//lean:ensures true
func RunPanMapkey() int {
	err := mkPanMapkey()
	_ = err.Error()
	return N
}

// pan_call

func fPanCall(s []string) string { return s[0] }

type GPanCall[T any] struct{ S []string }

func (g GPanCall[T]) Error() string { return fPanCall(g.S) }

//lean:trusted
//lean:ensures result != nil
func mkPanCall() error { return GPanCall[int]{} }

//lean:ensures true
func RunPanCall() int {
	err := mkPanCall()
	_ = err.Error()
	return N
}

// pan_call2

func fPanCall2(s []string) string { return hPanCall2(s) }

func hPanCall2(s []string) string { return s[0] }

type GPanCall2[T any] struct{ S []string }

func (g GPanCall2[T]) Error() string { return fPanCall2(g.S) }

//lean:trusted
//lean:ensures result != nil
func mkPanCall2() error { return GPanCall2[int]{} }

//lean:ensures true
func RunPanCall2() int {
	err := mkPanCall2()
	_ = err.Error()
	return N
}

// pan_repeat

type GPanRepeat[T any] struct{ N int }

func (g GPanRepeat[T]) Error() string { return strings.Repeat("x", g.N) }

//lean:trusted
//lean:ensures result != nil
func mkPanRepeat() error { return GPanRepeat[int]{N: -1} }

//lean:ensures true
func RunPanRepeat() int {
	err := mkPanRepeat()
	_ = err.Error()
	return N
}

// pan_grow

type GPanGrow[T any] struct{ N int }

func (g GPanGrow[T]) Error() string { var b strings.Builder; b.Grow(g.N); return b.String() }

//lean:trusted
//lean:ensures result != nil
func mkPanGrow() error { return GPanGrow[int]{N: -1} }

//lean:ensures true
func RunPanGrow() int {
	err := mkPanGrow()
	_ = err.Error()
	return N
}

// pan_convert

type GPanConvert[T any] struct{ S []string }

func (g GPanConvert[T]) Error() string { x := [1]string(g.S); return x[0] }

//lean:trusted
//lean:ensures result != nil
func mkPanConvert() error { return GPanConvert[int]{} }

//lean:ensures true
func RunPanConvert() int {
	err := mkPanConvert()
	_ = err.Error()
	return N
}

// pan_wrap

type GPanWrap[T any] struct{ E error }

func (g GPanWrap[T]) Error() string { return g.E.Error() }

//lean:trusted
//lean:ensures result != nil
func mkPanWrap() error { return GPanWrap[int]{} }

//lean:ensures true
func RunPanWrap() int {
	err := mkPanWrap()
	_ = err.Error()
	return N
}

// ok_pan_recv

type GOkPanRecv[T any] struct {
	S string
	P *int
}

func (g *GOkPanRecv[T]) Error() string { return g.S }

//lean:trusted
//lean:ensures result != nil
func mkOkPanRecv() error { return &GOkPanRecv[int]{} }

//lean:ensures true
func RunOkPanRecv() int {
	err := mkOkPanRecv()
	_ = err.Error()
	return N
}

// ok_pan_plain

type GOkPanPlain[T any] struct {
	S []string
	M map[string]string
	N int
	F float64
}

func (g GOkPanPlain[T]) Error() string {
	s := ""
	for _, x := range g.S {
		s = x
	}
	if len(g.S) > 1 && g.N/2 == 1 && g.N<<2 == 4 && g.F/g.F == 1 {
		return g.M[s]
	}
	var b strings.Builder
	b.WriteString(strings.ToUpper(s))
	return b.String()
}

//lean:trusted
//lean:ensures result != nil
func mkOkPanPlain() error { return GOkPanPlain[int]{} }

//lean:ensures true
func RunOkPanPlain() int {
	err := mkOkPanPlain()
	_ = err.Error()
	return N
}
