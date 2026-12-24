// Package srcfunc calls function values with a value whose String method has
// an effect (issue #930). Only the functions with Ok are accepted.
package srcfunc

import (
	"fmt"

	"example.com/fmtcross/depfn"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// fn_var

//lean:requires N == 0
//lean:ensures result == 0
func RunFnVar() int {
	f := depfn.Show
	f(BadS{1})
	return N
}

// fn_reassign

//lean:requires N == 0
//lean:ensures result == 0
func RunFnReassign() int {
	f := func(v any) {}
	f = depfn.Show
	f(BadS{1})
	return N
}

// fn_closure

//lean:requires N == 0
//lean:ensures result == 0
func RunFnClosure() int {
	f := func(v any) {}
	set := func() { f = depfn.Show }
	set()
	f(BadS{1})
	return N
}

// fn_ptr

//lean:requires N == 0
//lean:ensures result == 0
func RunFnPtr() int {
	f := func(v any) {}
	p := &f
	*p = depfn.Show
	f(BadS{1})
	return N
}

// fn_copy

//lean:requires N == 0
//lean:ensures result == 0
func RunFnCopy() int {
	f := depfn.Show
	g := f
	g(BadS{1})
	return N
}

// fn_copy2

//lean:requires N == 0
//lean:ensures result == 0
func RunFnCopy2() int {
	var fFnCopy2 func(any)
	g := func(v any) {}
	g = fFnCopy2
	fFnCopy2 = depfn.Show
	g = fFnCopy2
	g(BadS{1})
	return N
}

// fn_param

func callFnParam(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParam() int {
	callFnParam(depfn.Show)
	return N
}

// fn_param_two

func callFnParamTwo(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamTwo() int {
	callFnParamTwo(func(v any) {})
	callFnParamTwo(depfn.Show)
	return N
}

// fn_param_set

func callFnParamSet(f func(any)) { f = depfn.Show; f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamSet() int {
	callFnParamSet(func(v any) {})
	return N
}

// fn_param_val

func callFnParamVal(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamVal() int {
	h := callFnParamVal
	h(depfn.Show)
	return N
}

// fn_param_var

func callFnParamVar(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamVar() int {
	g := depfn.Show
	callFnParamVar(g)
	return N
}

// fn_param_chain

func callFnParamChain(f func(any))  { f(BadS{1}) }
func call2FnParamChain(f func(any)) { callFnParamChain(f) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamChain() int {
	call2FnParamChain(depfn.Show)
	return N
}

// fn_param_rec

func callFnParamRec(f func(any), n int) {
	if n == 0 {
		f(BadS{1})
		return
	}
	callFnParamRec(f, n-1)
}

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamRec() int {
	callFnParamRec(depfn.Show, 2)
	return N
}

// fn_param_tuple

func mkFnParamTuple() (func(any), int)    { return depfn.Show, 1 }
func callFnParamTuple(f func(any), n int) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamTuple() int {
	callFnParamTuple(mkFnParamTuple())
	return N
}

// fn_param_variadic

func callFnParamVariadic(fs ...func(any)) { fs[0](BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamVariadic() int {
	callFnParamVariadic(depfn.Show)
	return N
}

// fn_param_exported

func CallFnParamExported(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamExported() int {
	CallFnParamExported(depfn.Show)
	return N
}

// fn_param_method

type TFnParamMethod struct{}

func (TFnParamMethod) call(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamMethod() int {
	TFnParamMethod{}.call(depfn.Show)
	return N
}

// fn_param_generic

func callFnParamGeneric[X any](f func(any), x X) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamGeneric() int {
	callFnParamGeneric[int](depfn.Show, 1)
	return N
}

// fn_param_go

func callFnParamGo(f func(any), c chan int) { f(BadS{1}); c <- 1 }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamGo() int {
	c := make(chan int)
	go callFnParamGo(depfn.Show, c)
	<-c
	return N
}

// fn_param_defer

func gFnParamDefer()               { defer callFnParamDefer(depfn.Show) }
func callFnParamDefer(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamDefer() int {
	gFnParamDefer()
	return N
}

// fn_slice

//lean:requires N == 0
//lean:ensures result == 0
func RunFnSlice() int {
	for _, f := range []func(any){depfn.Show} {
		f(BadS{1})
	}
	return N
}

// fn_range_assign

//lean:requires N == 0
//lean:ensures result == 0
func RunFnRangeAssign() int {
	f := func(v any) {}
	for _, f = range []func(any){depfn.Show} {
	}
	f(BadS{1})
	return N
}

// fn_field

type SFnField struct{ f func(any) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnField() int {
	s := SFnField{depfn.Show}
	s.f(BadS{1})
	return N
}

// fn_multi

//lean:requires N == 0
//lean:ensures result == 0
func RunFnMulti() int {
	f, g := depfn.Show, func(v any) {}
	g(BadS{1})
	f(BadS{1})
	return N
}

// fn_tuple

func mkFnTuple() (func(any), int) { return depfn.Show, 1 }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnTuple() int {
	f, _ := mkFnTuple()
	f(BadS{1})
	return N
}

// fn_get

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGet() int {
	f := depfn.Get()
	f(BadS{1})
	return N
}

// fn_methodval

//lean:requires N == 0
//lean:ensures result == 0
func RunFnMethodval() int {
	f := depfn.T{}.Show
	f(BadS{1})
	return N
}

// fn_depvar

//lean:requires N == 0
//lean:ensures result == 0
func RunFnDepvar() int {
	f := depfn.F
	f(BadS{1})
	return N
}

// fn_embedded

type EFnEmbedded struct{ depfn.T }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnEmbedded() int {
	f := EFnEmbedded{}.Show
	f(BadS{1})
	return N
}

// fn_conv

type FnFnConv func(any)

//lean:requires N == 0
//lean:ensures result == 0
func RunFnConv() int {
	f := FnFnConv(depfn.Show)
	f(BadS{1})
	return N
}

// fn_lit_inner

//lean:requires N == 0
//lean:ensures result == 0
func RunFnLitInner() int {
	f := func(v any) { depfn.Show(v) }
	f(BadS{1})
	return N
}

// fn_lit_print

//lean:requires N == 0
//lean:ensures result == 0
func RunFnLitPrint() int {
	f := func(v any) { fmt.Println(v) }
	f(BadS{1})
	return N
}

// fn_own_calls

func ownFnOwnCalls(v any) { depfn.Show(v) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnOwnCalls() int {
	f := ownFnOwnCalls
	f(BadS{1})
	return N
}

// fn_direct_lit

//lean:requires N == 0
//lean:ensures result == 0
func RunFnDirectLit() int {
	func(v any) { depfn.Show(v) }(BadS{1})
	return N
}

// fn_iface

type IFnIface interface{ Show(any) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnIface() int {
	var iFnIface IFnIface = depfn.T{}
	f := iFnIface.Show
	f(BadS{1})
	return N
}

// fn_global

var FFnGlobal = depfn.Show

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobal() int {
	FFnGlobal(BadS{1})
	return N
}

// fn_global_set

var f0FnGlobalSet = func(v any) {}

func setFnGlobalSet() { f0FnGlobalSet = depfn.Show }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalSet() int {
	setFnGlobalSet()
	f0FnGlobalSet(BadS{1})
	return N
}

// fn_global_ptr

var f0FnGlobalPtr = func(v any) {}

func setFnGlobalPtr(p *func(any)) { *p = depfn.Show }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalPtr() int {
	setFnGlobalPtr(&f0FnGlobalPtr)
	f0FnGlobalPtr(BadS{1})
	return N
}

// fn_global_init

var f0FnGlobalInit func(any)

func init() { f0FnGlobalInit = depfn.Show }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalInit() int {
	f0FnGlobalInit(BadS{1})
	return N
}

// fn_global_lit

var f0FnGlobalLit = func(v any) { depfn.Show(v) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalLit() int {
	f0FnGlobalLit(BadS{1})
	return N
}

// fn_global_print

var f0FnGlobalPrint = func(v any) { fmt.Println(v) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalPrint() int {
	f0FnGlobalPrint(BadS{1})
	return N
}

// fn_global_range

var f0FnGlobalRange = func(v any) {}

func setFnGlobalRange() {
	for _, f0FnGlobalRange = range []func(any){depfn.Show} {
	}
}

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalRange() int {
	setFnGlobalRange()
	f0FnGlobalRange(BadS{1})
	return N
}

// ok_fn_global

var f0OkFnGlobal = func(v any) {}

//lean:requires N == 0
//lean:ensures result == 0
func RunOkFnGlobal() int {
	f0OkFnGlobal(BadS{1})
	return N
}

// fn_named_result

func mkFnNamedResult() (f func(any)) { f = depfn.Show; return }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnNamedResult() int {
	f := mkFnNamedResult()
	f(BadS{1})
	return N
}

// fn_ret_named

func mkFnRetNamed() (f func(any)) {
	defer func() { f(BadS{1}) }()
	return depfn.Show
}

//lean:requires N == 0
//lean:ensures result == 0
func RunFnRetNamed() int {
	mkFnRetNamed()
	return N
}

// ok_fn_lit

//lean:requires N == 0
//lean:ensures result == 0
func RunOkFnLit() int {
	f := func(n BadS, m string) { fmt.Println(m) }
	f(BadS{1}, "x")
	return N
}

// ok_fn_param

func callOkFnParam(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunOkFnParam() int {
	callOkFnParam(func(v any) {})
	return N
}

// fn_param_exported2

func CallFnParamExported2(f func(any)) { f(BadS{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunFnParamExported2() int {
	CallFnParamExported2(func(v any) {})
	return N
}

// fn_global_exported

var F0FnGlobalExported = func(v any) {}

//lean:requires N == 0
//lean:ensures result == 0
func RunFnGlobalExported() int {
	F0FnGlobalExported(BadS{1})
	return N
}
