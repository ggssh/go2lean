// Package srcvalue prints interface values from many places (issue #930).
// Each function has the name of its case. In the ones with Ok nothing has an
// effect, and all others run the Error or String method of Bad or BadS, or can.
package srcvalue

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"reflect"
	"strconv"

	"example.com/fmtcross/depsrc"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// src_param

func fSrcParam(err error) { fmt.Println(err) }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcParam() int {
	fSrcParam(Bad{1})
	return N
}

// src_branch

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcBranch() int {
	_, err := os.Stat("/nope")
	if err != nil {
		err = Bad{1}
	}
	fmt.Println(err)
	return N
}

// src_closure

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcClosure() int {
	_, err := os.Stat("/nope")
	set := func() { err = Bad{1} }
	set()
	fmt.Println(err)
	return N
}

// src_named_defer

func fSrcNamedDefer() (err error) {
	defer func() { fmt.Println(err) }()
	return Bad{1}
}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcNamedDefer() int {
	_ = fSrcNamedDefer()
	return N
}

// src_named_defer2

func gSrcNamedDefer2() (int, error) { return 1, Bad{1} }
func fSrcNamedDefer2() (n int, err error) {
	defer func() { fmt.Println(err) }()
	return gSrcNamedDefer2()
}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcNamedDefer2() int {
	_, _ = fSrcNamedDefer2()
	return N
}

// src_defer_set

func fSrcDeferSet() (err error) {
	defer func() { err = Bad{1} }()
	return nil
}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDeferSet() int {
	fmt.Println(fSrcDeferSet())
	return N
}

// src_ptr

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPtr() int {
	var errSrcPtr error
	p := &errSrcPtr
	*p = Bad{1}
	fmt.Println(errSrcPtr)
	return N
}

// src_ptr2

func setSrcPtr2(p *error) { *p = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPtr2() int {
	var errSrcPtr2 error
	setSrcPtr2(&errSrcPtr2)
	fmt.Println(errSrcPtr2)
	return N
}

// src_range_assign

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcRangeAssign() int {
	var errSrcRangeAssign error
	for _, errSrcRangeAssign = range []error{Bad{1}} {
	}
	fmt.Println(errSrcRangeAssign)
	return N
}

// src_range_def

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcRangeDef() int {
	for _, err := range []error{Bad{1}} {
		fmt.Println(err)
	}
	return N
}

// src_chan

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcChan() int {
	c := make(chan error, 1)
	c <- Bad{1}
	err := <-c
	fmt.Println(err)
	return N
}

// src_select

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcSelect() int {
	c := make(chan error, 1)
	c <- Bad{1}
	var errSrcSelect error
	select {
	case errSrcSelect = <-c:
	}
	fmt.Println(errSrcSelect)
	return N
}

// src_assert

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAssert() int {
	var vSrcAssert any = Bad{1}
	err := vSrcAssert.(error)
	fmt.Println(err)
	return N
}

// src_assert_ok

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAssertOk() int {
	var vSrcAssertOk any = Bad{1}
	err, _ := vSrcAssertOk.(error)
	fmt.Println(err)
	return N
}

// src_map

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcMap() int {
	m := map[string]error{"a": Bad{1}}
	err := m["a"]
	fmt.Println(err)
	return N
}

// src_map_ok

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcMapOk() int {
	m := map[string]error{"a": Bad{1}}
	err, _ := m["a"]
	fmt.Println(err)
	return N
}

// src_naked

func fSrcNaked() (err error) { err = Bad{1}; return }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcNaked() int {
	fmt.Println(fSrcNaked())
	return N
}

// src_tuple

func gSrcTuple() (int, error) { return 1, Bad{1} }
func fSrcTuple() (int, error) { return gSrcTuple() }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcTuple() int {
	_, err := fSrcTuple()
	fmt.Println(err)
	return N
}

// src_rec

func fSrcRec(n int) error {
	if n == 0 {
		return Bad{1}
	}
	return fSrcRec(n - 1)
}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcRec() int {
	err := fSrcRec(3)
	fmt.Println(err)
	return N
}

// src_mutual

func fSrcMutual(n int) error {
	if n == 0 {
		return nil
	}
	return gSrcMutual(n - 1)
}
func gSrcMutual(n int) error {
	if n == 0 {
		return Bad{1}
	}
	return fSrcMutual(n - 1)
}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcMutual() int {
	err := fSrcMutual(3)
	fmt.Println(err)
	return N
}

// src_errorf

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcErrorf() int {
	err := fmt.Errorf("x: %w", Bad{1})
	_ = err
	return N
}

// src_errorf_arg

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcErrorfArg() int {
	e := error(Bad{1})
	err := fmt.Errorf("x: %w", e)
	_ = err
	return N
}

// src_join

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcJoin() int {
	err := errors.Join(errors.New("x"), Bad{1})
	fmt.Println(err)
	return N
}

// src_join2

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcJoin2() int {
	err := errors.Join([]error{Bad{1}}...)
	fmt.Println(err)
	return N
}

// src_unwrap

//lean:trusted
func mkSrcUnwrap() error { return &fs.PathError{Op: "x", Path: "y", Err: Bad{1}} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcUnwrap() int {
	err := errors.Unwrap(mkSrcUnwrap())
	fmt.Println(err)
	return N
}

// src_patherr

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPatherr() int {
	err := error(&fs.PathError{Op: "x", Path: "y", Err: Bad{1}})
	fmt.Println(err)
	return N
}

// src_patherr2

func mkSrcPatherr2() error { return &fs.PathError{Op: "x", Path: "y", Err: Bad{1}} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPatherr2() int {
	err := mkSrcPatherr2()
	fmt.Println(err)
	return N
}

// src_trusted

//lean:trusted
func mkSrcTrusted() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcTrusted() int {
	err := mkSrcTrusted()
	fmt.Println(err)
	return N
}

// src_depwrap

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepwrap() int {
	err := depsrc.WrapSrcDepwrap(Bad{1})
	fmt.Println(err)
	return N
}

// src_depwrap2

//lean:trusted
func mkSrcDepwrap2() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepwrap2() int {
	err := depsrc.WrapSrcDepwrap2(mkSrcDepwrap2())
	fmt.Println(err)
	return N
}

// src_deplocalvar

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDeplocalvar() int {
	err := depsrc.FSrcDeplocalvar()
	fmt.Println(err)
	N = depsrc.NSrcDeplocalvar
	return N
}

// src_depgen

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepgen() int {
	err := depsrc.FSrcDepgen(Bad{1})
	fmt.Println(err)
	return N
}

// src_depiface

type ISrcDepiface struct{}

func (ISrcDepiface) Get() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepiface() int {
	err := depsrc.FSrcDepiface(ISrcDepiface{})
	fmt.Println(err)
	return N
}

// src_depcb

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepcb() int {
	err := depsrc.FSrcDepcb(func() error { return Bad{1} })
	fmt.Println(err)
	return N
}

// src_depfield

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepfield() int {
	err := depsrc.SSrcDepfield{E: Bad{1}}.Get()
	fmt.Println(err)
	return N
}

// src_depouter

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepouter() int {
	err := depsrc.FSrcDepouter(Bad{1})
	fmt.Println(err)
	return N
}

// src_pkgvar

var ESrcPkgvar error = Bad{1}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPkgvar() int {
	fmt.Println(ESrcPkgvar)
	return N
}

// src_pkgvar_init

var ESrcPkgvarInit = errors.New("x")

func init() { ESrcPkgvarInit = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPkgvarInit() int {
	fmt.Println(ESrcPkgvarInit)
	return N
}

// src_pkgvar_fn

var ESrcPkgvarFn = errors.New("x")

//lean:trusted
func setSrcPkgvarFn() { ESrcPkgvarFn = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPkgvarFn() int {
	setSrcPkgvarFn()
	fmt.Println(ESrcPkgvarFn)
	return N
}

// src_pkgvar_ptr

var ESrcPkgvarPtr = errors.New("x")

//lean:trusted
func setSrcPkgvarPtr() { p := &ESrcPkgvarPtr; *p = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPkgvarPtr() int {
	setSrcPkgvarPtr()
	fmt.Println(ESrcPkgvarPtr)
	return N
}

// src_any_struct

type SSrcAnyStruct struct{ F Bad }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAnyStruct() int {
	var vSrcAnyStruct any = SSrcAnyStruct{Bad{1}}
	fmt.Println(vSrcAnyStruct)
	return N
}

// src_any_slice

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAnySlice() int {
	var vSrcAnySlice any = []Bad{{1}}
	fmt.Println(vSrcAnySlice)
	return N
}

// src_any_ptr

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAnyPtr() int {
	var vSrcAnyPtr any = &Bad{1}
	fmt.Println(vSrcAnyPtr)
	return N
}

// src_any_map

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAnyMap() int {
	var vSrcAnyMap any = map[int]BadS{1: {1}}
	fmt.Println(vSrcAnyMap)
	return N
}

// src_any_iface

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcAnyIface() int {
	var vSrcAnyIface any = []any{Bad{1}}
	fmt.Println(vSrcAnyIface)
	return N
}

// src_reflect

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcReflect() int {
	var vSrcReflect any = reflect.ValueOf(Bad{1})
	fmt.Println(vSrcReflect)
	return N
}

// src_reflect2

//lean:trusted
func mkSrcReflect2() any { return reflect.ValueOf(Bad{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcReflect2() int {
	v := mkSrcReflect2()
	fmt.Println(v)
	return N
}

// src_method_field

type SSrcMethodField struct{ e error }

func (s SSrcMethodField) Get() error { return s.e }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcMethodField() int {
	err := SSrcMethodField{Bad{1}}.Get()
	fmt.Println(err)
	return N
}

// src_iface_method

type GSrcIfaceMethod interface{ Get() error }

type ISrcIfaceMethod struct{}

func (ISrcIfaceMethod) Get() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcIfaceMethod() int {
	var gSrcIfaceMethod GSrcIfaceMethod = ISrcIfaceMethod{}
	err := gSrcIfaceMethod.Get()
	fmt.Println(err)
	return N
}

// src_generic

func FSrcGeneric[T error](e T) error { return e }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcGeneric() int {
	err := FSrcGeneric(Bad{1})
	fmt.Println(err)
	return N
}

// src_generic2

func FSrcGeneric2[T any](e T) T { return e }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcGeneric2() int {
	err := FSrcGeneric2[error](Bad{1})
	fmt.Println(err)
	return N
}

// src_shadow

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcShadow() int {
	_, err := os.Stat("/nope")
	if err != nil {
		err := error(Bad{1})
		fmt.Println(err)
	}
	return N
}

// src_switch

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcSwitch() int {
	var vSrcSwitch any = Bad{1}
	switch e := vSrcSwitch.(type) {
	case error:
		fmt.Println(e)
	}
	return N
}

// src_switch2

//lean:trusted
func mkSrcSwitch2() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcSwitch2() int {
	v := mkSrcSwitch2()
	switch e := v.(type) {
	case error:
		fmt.Println(e)
	}
	return N
}

// src_ifinit

func mkSrcIfinit() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcIfinit() int {
	if err := mkSrcIfinit(); err != nil {
		fmt.Println(err)
	}
	return N
}

// src_conv

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcConv() int {
	fmt.Println(any(error(Bad{1})))
	return N
}

// src_lit

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcLit() int {
	mk := func() error { return Bad{1} }
	err := mk()
	fmt.Println(err)
	return N
}

// src_lit_direct

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcLitDirect() int {
	fmt.Println(func() error { return Bad{1} }())
	return N
}

// src_methodval

type SSrcMethodval struct{}

func (SSrcMethodval) Mk() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcMethodval() int {
	f := SSrcMethodval{}.Mk
	err := f()
	fmt.Println(err)
	return N
}

// src_method

type SSrcMethod struct{}

func (SSrcMethod) Mk() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcMethod() int {
	err := SSrcMethod{}.Mk()
	fmt.Println(err)
	return N
}

// src_embedded_iface

type GSrcEmbeddedIface interface{ Get() error }

type ISrcEmbeddedIface struct{}

func (ISrcEmbeddedIface) Get() error { return Bad{1} }

type SSrcEmbeddedIface struct{ GSrcEmbeddedIface }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcEmbeddedIface() int {
	err := SSrcEmbeddedIface{ISrcEmbeddedIface{}}.Get()
	fmt.Println(err)
	return N
}

// src_swap

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcSwap() int {
	a, b := errors.New("x"), error(Bad{1})
	a, b = b, a
	fmt.Println(a)
	return N
}

// src_embed

type ESrcEmbed struct{ Bad }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcEmbed() int {
	err := error(ESrcEmbed{})
	fmt.Println(err)
	return N
}

// src_errorcall

//lean:trusted
func mkSrcErrorcall() error { return GSrcErrorcall[int]{} }

type GSrcErrorcall[T any] struct{ V T }

func (GSrcErrorcall[T]) Error() string { N++; return "g" }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcErrorcall() int {
	err := mkSrcErrorcall()
	_ = err.Error()
	return N
}

// src_errorcall2

func mkSrcErrorcall2() error { return mk2SrcErrorcall2() }

//lean:trusted
func mk2SrcErrorcall2() error { return GSrcErrorcall2[int]{} }

type GSrcErrorcall2[T any] struct{ V T }

func (GSrcErrorcall2[T]) Error() string { N++; return "g" }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcErrorcall2() int {
	err := mkSrcErrorcall2()
	_ = err.Error()
	return N
}

// src_goto

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcGoto() int {
	err := errors.New("x")
	i := 0
	for i < 2 {
		fmt.Println(err)
		err = Bad{1}
		i++
	}
	return N
}

// src_varspec

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcVarspec() int {
	var aSrcVarspec, errSrcVarspec = 1, error(Bad{1})
	_ = aSrcVarspec
	fmt.Println(errSrcVarspec)
	return N
}

// src_varspec_tuple

func fSrcVarspecTuple() (int, error) { return 1, Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcVarspecTuple() int {
	var aSrcVarspecTuple, errSrcVarspecTuple = fSrcVarspecTuple()
	_ = aSrcVarspecTuple
	fmt.Println(errSrcVarspecTuple)
	return N
}

// src_ptrconcrete

func mkSrcPtrconcrete() error { var p *PBSrcPtrconcrete = &PBSrcPtrconcrete{1}; return p }

type PBSrcPtrconcrete struct{ X int }

func (*PBSrcPtrconcrete) Error() string { N++; return "p" }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcPtrconcrete() int {
	err := mkSrcPtrconcrete()
	fmt.Println(err)
	return N
}

// src_nilfirst

func fSrcNilfirst() error { return Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcNilfirst() int {
	var errSrcNilfirst error
	if N == 0 {
		errSrcNilfirst = fSrcNilfirst()
	}
	fmt.Println(errSrcNilfirst)
	return N
}

// src_goroutine_assign

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcGoroutineAssign() int {
	var errSrcGoroutineAssign error
	done := make(chan int)
	go func() { errSrcGoroutineAssign = Bad{1}; done <- 1 }()
	<-done
	fmt.Println(errSrcGoroutineAssign)
	return N
}

// src_result_lit_named

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcResultLitNamed() int {
	f := func() (err error) { defer func() { fmt.Println(err) }(); return Bad{1} }
	_ = f()
	return N
}

// ok_stat

//lean:requires N == 0
//lean:ensures result == 0
func RunOkStat() int {
	_, err := os.Stat("/nope")
	fmt.Println(err)
	return N
}

// ok_wrap

func fOkWrap() error {
	if err := os.MkdirAll("/proc/x/y", 0755); err != nil {
		return fmt.Errorf("mk: %w", err)
	}
	return nil
}

//lean:requires N == 0
//lean:ensures result == 0
func RunOkWrap() int {
	if err := fOkWrap(); err != nil {
		fmt.Println(err)
	}
	return N
}

// ok_atoi

//lean:requires N == 0
//lean:ensures result == 0
func RunOkAtoi() int {
	_, err := strconv.Atoi("z")
	if err != nil {
		fmt.Println(err)
	}
	return N
}

// ok_dep

//lean:requires N == 0
//lean:ensures result == 0
func RunOkDep() int {
	err := depsrc.FOkDep(1)
	fmt.Println(err)
	return N
}

// ok_depwrap

//lean:requires N == 0
//lean:ensures result == 0
func RunOkDepwrap() int {
	err := depsrc.FOkDepwrap()
	fmt.Println(err)
	return N
}

// ok_unknown_wrap

func fOkUnknownWrap(e error) error {
	if e == nil {
		return nil
	}
	return errors.New("y")
}

//lean:requires N == 0
//lean:ensures result == 0
func RunOkUnknownWrap() int {
	err := fOkUnknownWrap(errors.New("x"))
	fmt.Println(err)
	return N
}

// ok_p_msg

var NOkPMsg int

//lean:trusted
func mkOkPMsg() error { return &depsrc.EOkPMsg{S: []string{"a"}, M: "m"} }

//lean:ensures true
func RunOkPMsg() int {
	err := mkOkPMsg()
	_ = err.Error()
	return NOkPMsg
}

// ok_nested

//lean:requires N == 0
//lean:ensures result == 0
func RunOkNested() int {
	fmt.Println(depsrc.TOkNested{})
	return N
}

// ok_dep_table

//lean:requires N == 0
//lean:ensures result == 0
func RunOkDepTable() int {
	fmt.Println(depsrc.RedOkDepTable)
	return N
}

// ok_unused_bad

//lean:requires N == 0
//lean:ensures result == 0
func RunOkUnusedBad() int {
	N = 0
	return N
}

// src_param_set

func fSrcParamSet(err error) {
	if err == nil {
		err = errors.New("x")
	}
	fmt.Println(err)
}

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcParamSet() int {
	fSrcParamSet(Bad{1})
	return N
}

// src_dep_var

//lean:trusted
func setSrcDepVar() { depsrc.ErrSrcDepVar = Bad{1} }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepVar() int {
	setSrcDepVar()
	fmt.Println(depsrc.ErrSrcDepVar)
	return N
}

// src_depany

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepany() int {
	v := depsrc.FSrcDepany(Bad{1})
	fmt.Println(v)
	return N
}

// src_depunwrap

//lean:trusted
func regSrcDepunwrap() { depsrc.RegSrcDepunwrap(Bad{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunSrcDepunwrap() int {
	regSrcDepunwrap()
	_ = depsrc.UnwSrcDepunwrap(depsrc.GetSrcDepunwrap())
	return N
}
