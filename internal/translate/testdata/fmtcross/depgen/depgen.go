// Package depgen has generic functions that print or keep their argument.
package depgen

import (
	"fmt"
	"sync/atomic"
	"unsafe"
)

var saved any
var keep func() any

func Flush() {
	if saved != nil {
		fmt.Println(saved)
	}
	if keep != nil {
		fmt.Println(keep())
	}
}

func hold(v any)         { saved = v }
func holdf(f func() any) { keep = f }

// g_print

func FGPrint[T any](v T) { fmt.Println(v) }

// g_any

func FGAny[T any](v T) { saved = v }

// g_anyconv

func FGAnyconv[T any](v T) { saved = any(v) }

// g_hold

func FGHold[T any](v T) { hold(v) }

// g_hold2

func FGHold2[T any](v T) { gGHold2(v) }
func gGHold2[T any](v T) { hold(v) }

// g_litany

func FGLitany[T any](v T) { holdf(func() any { return v }) }

// g_litany2

func FGLitany2[T any](v T) { keep = func() any { return v } }

// g_litvar

func FGLitvar[T any](v T) { f := func() (r any) { return v }; saved = f() }

// g_chan

func FGChan[T any](v T) { ch := make(chan any, 1); ch <- v; saved = <-ch }

// g_slice

func FGSlice[T any](v T) { s := []any{v}; saved = s[0] }

// g_map

func FGMap[T comparable](v T) {
	m := map[any]int{v: 1}
	for k := range m {
		saved = k
	}
}

// g_struct

type boxGStruct struct{ v any }

func FGStruct[T any](v T) { b := boxGStruct{v}; saved = b.v }

// g_method

func FGMethod[T fmt.Stringer](v T) { _ = v.String() }

// g_box

type BoxGBox[T any] struct{ V T }

func (b BoxGBox[T]) Show() { fmt.Println(b.V) }
func FGBox[T any](v T)     { BoxGBox[T]{v}.Show() }

// g_ptr

func FGPtr[T any](v T) { hold(&v) }

// g_sl

func FGSl[T any](v T) { hold([]T{v}) }

// g_sprint

func FGSprint[T any](v T) string { return fmt.Sprint(v) }

// g_panic

func FGPanic[T any](v T) { defer func() { fmt.Println(recover()) }(); panic(v) }

// g_ret_any

func FGRetAny[T any](v T) any { return v }

// g_named_any

func FGNamedAny[T any](v T) (r any) { r = v; return }

// g_cb

func FGCb[T any](v T, f func(T)) { f(v) }
func PGCb[T any](v T)            { fmt.Println(v) }

// g_cb2

func FGCb2[T any](v T, f func(any)) { f(v) }

// g_unsafe

func FGUnsafe[T any](v T) { p := unsafe.Pointer(&v); saved = *(*SGUnsafe)(p) }

type SGUnsafe struct{ X int }

func (SGUnsafe) String() string { return "s" }

// g_switch

func FGSwitch[T any](v T) {
	switch x := any(v).(type) {
	case fmt.Stringer:
		_ = x.String()
	}
}

// g_atomic

func FGAtomic[T any](v T) { var a atomic.Value; a.Store(v); saved = a.Load() }

// g_global_generic

func FGGlobalGeneric[T any](v T) {
	x := []T{v}
	for _, y := range x {
		saved = y
	}
}

// g_errarg

func FGErrarg[T error](v T) { var e error = v; saved = e }

// g_errarg2

func FGErrarg2[T error](v T) error { return v }

// g_defer

func FGDefer[T any](v T) { defer hold(v) }

// g_embedlit

type AGEmbedlit struct{ any }

func FGEmbedlit[T any](v T) { hold(AGEmbedlit{v}) }

// g_panic2

func FGPanic2[T any](v T) { panic(v) }
