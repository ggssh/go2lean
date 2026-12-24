// Package srcgen gives a value whose String method has an effect to generic
// functions of another package (issue #930), which can print it.
package srcgen

import (
	"fmt"

	"example.com/fmtcross/depgen"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// g_print

//lean:requires N == 0
//lean:ensures result == 0
func RunGPrint() int {
	depgen.FGPrint(BadS{1})
	depgen.Flush()
	return N
}

// g_any

//lean:requires N == 0
//lean:ensures result == 0
func RunGAny() int {
	depgen.FGAny(BadS{1})
	depgen.Flush()
	return N
}

// g_anyconv

//lean:requires N == 0
//lean:ensures result == 0
func RunGAnyconv() int {
	depgen.FGAnyconv(BadS{1})
	depgen.Flush()
	return N
}

// g_hold

//lean:requires N == 0
//lean:ensures result == 0
func RunGHold() int {
	depgen.FGHold(BadS{1})
	depgen.Flush()
	return N
}

// g_hold2

//lean:requires N == 0
//lean:ensures result == 0
func RunGHold2() int {
	depgen.FGHold2(BadS{1})
	depgen.Flush()
	return N
}

// g_litany

//lean:requires N == 0
//lean:ensures result == 0
func RunGLitany() int {
	depgen.FGLitany(BadS{1})
	depgen.Flush()
	return N
}

// g_litany2

//lean:requires N == 0
//lean:ensures result == 0
func RunGLitany2() int {
	depgen.FGLitany2(BadS{1})
	depgen.Flush()
	return N
}

// g_litvar

//lean:requires N == 0
//lean:ensures result == 0
func RunGLitvar() int {
	depgen.FGLitvar(BadS{1})
	depgen.Flush()
	return N
}

// g_chan

//lean:requires N == 0
//lean:ensures result == 0
func RunGChan() int {
	depgen.FGChan(BadS{1})
	depgen.Flush()
	return N
}

// g_slice

//lean:requires N == 0
//lean:ensures result == 0
func RunGSlice() int {
	depgen.FGSlice(BadS{1})
	depgen.Flush()
	return N
}

// g_map

//lean:requires N == 0
//lean:ensures result == 0
func RunGMap() int {
	depgen.FGMap(BadS{1})
	depgen.Flush()
	return N
}

// g_struct

//lean:requires N == 0
//lean:ensures result == 0
func RunGStruct() int {
	depgen.FGStruct(BadS{1})
	depgen.Flush()
	return N
}

// g_method

//lean:requires N == 0
//lean:ensures result == 0
func RunGMethod() int {
	depgen.FGMethod(BadS{1})
	depgen.Flush()
	return N
}

// g_box

//lean:requires N == 0
//lean:ensures result == 0
func RunGBox() int {
	depgen.FGBox(BadS{1})
	depgen.Flush()
	return N
}

// g_ptr

//lean:requires N == 0
//lean:ensures result == 0
func RunGPtr() int {
	depgen.FGPtr(BadS{1})
	depgen.Flush()
	return N
}

// g_sl

//lean:requires N == 0
//lean:ensures result == 0
func RunGSl() int {
	depgen.FGSl(BadS{1})
	depgen.Flush()
	return N
}

// g_sprint

//lean:requires N == 0
//lean:ensures result == 0
func RunGSprint() int {
	_ = depgen.FGSprint(BadS{1})
	depgen.Flush()
	return N
}

// g_panic

//lean:requires N == 0
//lean:ensures result == 0
func RunGPanic() int {
	depgen.FGPanic(BadS{1})
	depgen.Flush()
	return N
}

// g_ret_any

//lean:requires N == 0
//lean:ensures result == 0
func RunGRetAny() int {
	fmt.Println(depgen.FGRetAny(BadS{1}))
	depgen.Flush()
	return N
}

// g_named_any

//lean:requires N == 0
//lean:ensures result == 0
func RunGNamedAny() int {
	fmt.Println(depgen.FGNamedAny(BadS{1}))
	depgen.Flush()
	return N
}

// g_cb

//lean:requires N == 0
//lean:ensures result == 0
func RunGCb() int {
	depgen.FGCb(BadS{1}, depgen.PGCb[BadS])
	depgen.Flush()
	return N
}

// g_cb2

//lean:requires N == 0
//lean:ensures result == 0
func RunGCb2() int {
	depgen.FGCb2(BadS{1}, func(v any) { fmt.Println(v) })
	depgen.Flush()
	return N
}

// g_unsafe

//lean:requires N == 0
//lean:ensures result == 0
func RunGUnsafe() int {
	depgen.FGUnsafe(BadS{1})
	depgen.Flush()
	return N
}

// g_switch

//lean:requires N == 0
//lean:ensures result == 0
func RunGSwitch() int {
	depgen.FGSwitch(BadS{1})
	depgen.Flush()
	return N
}

// g_atomic

//lean:requires N == 0
//lean:ensures result == 0
func RunGAtomic() int {
	depgen.FGAtomic(BadS{1})
	depgen.Flush()
	return N
}

// g_global_generic

//lean:requires N == 0
//lean:ensures result == 0
func RunGGlobalGeneric() int {
	depgen.FGGlobalGeneric(BadS{1})
	depgen.Flush()
	return N
}

// g_errarg

//lean:requires N == 0
//lean:ensures result == 0
func RunGErrarg() int {
	depgen.FGErrarg(Bad{1})
	depgen.Flush()
	return N
}

// g_errarg2

//lean:requires N == 0
//lean:ensures result == 0
func RunGErrarg2() int {
	fmt.Println(depgen.FGErrarg2(Bad{1}))
	depgen.Flush()
	return N
}

// g_defer

//lean:requires N == 0
//lean:ensures result == 0
func RunGDefer() int {
	depgen.FGDefer(BadS{1})
	depgen.Flush()
	return N
}

// g_embedlit

//lean:requires N == 0
//lean:ensures result == 0
func RunGEmbedlit() int {
	depgen.FGEmbedlit(BadS{1})
	depgen.Flush()
	return N
}

// g_panic2

//lean:requires N == 0
//lean:ensures result == 0
func RunGPanic2() int {
	depgen.FGPanic2(BadS{1})
	return N
}
