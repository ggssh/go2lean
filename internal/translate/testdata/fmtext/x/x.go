// Package x is of another module than package a.
package x

import (
	"fmt"
	"os"
	"strings"
)

// x_ptr
type EXPtr struct{ P *int }

func (e EXPtr) Error() string { *e.P = 5; return "x" }

func NewXPtr(p *int) error { return EXPtr{p} }

// x_unexp
type eXUnexp struct{ p *int }

func (eXUnexp *eXUnexp) Error() string { *eXUnexp.p = 5; return "x" }

func NewXUnexp(p *int) error { return &eXUnexp{p} }

// x_exit
type EXExit struct{ P *int }

func (e EXExit) Error() string { os.Exit(3); return "x" }

func NewXExit(p *int) error { return EXExit{p} }

// x_loop
type EXLoop struct{ P *int }

func (e EXLoop) Error() string {
	for {
	}
	return "x"
}

func NewXLoop(p *int) error { return EXLoop{p} }

// x_rec
type EXRec struct{ P *int }

func (e EXRec) Error() string { return "x" + e.Error() }

func NewXRec(p *int) error { return EXRec{p} }

// x_func
type EXFunc struct{ F func() }

func (e EXFunc) Error() string { e.F(); return "x" }

func NewXFunc(p *int) error { return EXFunc{func() { *p = 5 }} }

// x_iface
type SXIface interface{ Go() }

type EXIface struct{ Z SXIface }

func (e EXIface) Error() string { e.Z.Go(); return "x" }

// x_wrap
type EXWrap struct{ Err error }

func (e EXWrap) Error() string { return e.Err.Error() }

// x_wrap_unexp
type eXWrapUnexp struct{ err error }

func (eXWrapUnexp eXWrapUnexp) Error() string { return eXWrapUnexp.err.Error() }

func WXWrapUnexp(err error) error { return eXWrapUnexp{err} }

// x_print
type EXPrint struct{ V any }

func (e EXPrint) Error() string { return fmt.Sprint(e.V) }

// x_chan
type EXChan struct{ C chan int }

func (e EXChan) Error() string { <-e.C; return "x" }

// x_var
var PXVar *int

type EXVar struct{}

func (EXVar) Error() string { *PXVar = 5; return "x" }

func NewXVar(p *int) error { PXVar = p; return EXVar{} }

// x_cb
var FXCb func()

type EXCb struct{}

func (EXCb) Error() string { FXCb(); return "x" }

func NewXCb(p *int) error { FXCb = func() { *p = 5 }; return EXCb{} }

// x_varread
var TXVarread = "r"

type EXVarread struct{}

func (EXVarread) Error() string { return TXVarread }

// ok_x_pure
type EOkXPure struct{ N int }

func (EOkXPure) Error() string { return "x" }

// p_index
type EPIndex struct {
	T []string
	I int
}

func (e EPIndex) Error() string { return e.T[e.I] }

// p_index_fn
type EPIndexFn struct {
	T []string
	I int
}

func (e EPIndexFn) Error() string { return e.T[e.I] }

func NewPIndexFn() error { return EPIndexFn{} }

// p_div
type EPDiv struct{ A int }

func (e EPDiv) Error() string {
	if 1/e.A == 1 {
		return "x"
	}
	return "y"
}

// p_call
type EPCall struct{ A []int }

func fPCall(s []int) int { return s[0] }

func (e EPCall) Error() string {
	if fPCall(e.A) == 1 {
		return "x"
	}
	return "y"
}

// p_repeat
type EPRepeat struct{ A int }

func (e EPRepeat) Error() string { return strings.Repeat("x", e.A) }

// p_print
type EPPrint struct {
	T []string
	I int
}

func (e EPPrint) Error() string { return e.T[e.I] }

// x_varread2
var TXVarread2 = "r"

type EXVarread2 struct{}

func (EXVarread2) String() string { return TXVarread2 }
