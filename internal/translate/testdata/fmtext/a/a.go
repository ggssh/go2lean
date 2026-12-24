// Package a prints errors of another module, x, and calls their Error
// (issue #930). The source of x decides if they are pure, and if they can
// panic. Only the functions with Ok, and PPrint, are accepted.
package a

import (
	"fmt"

	"example.org/x"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// x_ptr
//
//lean:trusted
func mkXPtr() error { return x.NewXPtr(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXPtr() int {
	err := mkXPtr()
	fmt.Println(err)
	return N
}

// x_unexp
//
//lean:trusted
func mkXUnexp() error { return x.NewXUnexp(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXUnexp() int {
	err := mkXUnexp()
	fmt.Println(err)
	return N
}

// x_exit
//
//lean:trusted
func mkXExit() error { return x.NewXExit(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXExit() int {
	err := mkXExit()
	fmt.Println(err)
	return N
}

// x_loop
//
//lean:trusted
func mkXLoop() error { return x.NewXLoop(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXLoop() int {
	err := mkXLoop()
	fmt.Println(err)
	return N
}

// x_rec
//
//lean:trusted
func mkXRec() error { return x.NewXRec(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXRec() int {
	err := mkXRec()
	fmt.Println(err)
	return N
}

// x_func
//
//lean:trusted
func mkXFunc() error { return x.NewXFunc(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXFunc() int {
	err := mkXFunc()
	fmt.Println(err)
	return N
}

// x_iface
type GXIface struct{}

func (GXIface) Go() { N++ }

//lean:trusted
func mkXIface() error { return x.EXIface{Z: GXIface{}} }

//lean:requires N == 0
//lean:ensures result == 0
func RunXIface() int {
	err := mkXIface()
	fmt.Println(err)
	return N
}

// x_wrap
//
//lean:trusted
func mkXWrap() error { return x.EXWrap{Err: Bad{1}} }

//lean:requires N == 0
//lean:ensures result == 0
func RunXWrap() int {
	err := mkXWrap()
	fmt.Println(err)
	return N
}

// x_wrap_unexp
//
//lean:trusted
func mkXWrapUnexp() error { return x.WXWrapUnexp(Bad{1}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXWrapUnexp() int {
	err := mkXWrapUnexp()
	fmt.Println(err)
	return N
}

// x_print
//
//lean:trusted
func mkXPrint() error { return x.EXPrint{V: BadS{1}} }

//lean:requires N == 0
//lean:ensures result == 0
func RunXPrint() int {
	err := mkXPrint()
	fmt.Println(err)
	return N
}

// x_chan
//
//lean:trusted
func mkXChan() error { return x.EXChan{} }

//lean:ensures true
func RunXChan() int {
	err := mkXChan()
	fmt.Println(err)
	return N
}

// x_var
//
//lean:trusted
func mkXVar() error { return x.NewXVar(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXVar() int {
	err := mkXVar()
	fmt.Println(err)
	return N
}

// x_cb
//
//lean:trusted
func mkXCb() error { return x.NewXCb(&N) }

//lean:requires N == 0
//lean:ensures result == 0
func RunXCb() int {
	err := mkXCb()
	fmt.Println(err)
	return N
}

// x_varread
//
//lean:trusted
func setXVarread() { x.TXVarread = "xx" }

func textXVarread(errXVarread error) string { return fmt.Sprintf("%v", errXVarread) }

//lean:ensures true
func RunXVarread() int {
	var errXVarread error = x.EXVarread{}
	setXVarread()
	if len(textXVarread(errXVarread)) != 1 {
		return 1
	}
	return N
}

// ok_x_pure
//
//lean:trusted
func mkOkXPure() error { return x.EOkXPure{} }

//lean:ensures true
func RunOkXPure() int {
	err := mkOkXPure()
	fmt.Println(err)
	return N
}

// p_index
//
//lean:trusted
func mkPIndex() error { return x.EPIndex{} }

//lean:ensures true
func RunPIndex() int {
	err := mkPIndex()
	_ = err.Error()
	return N
}

// p_index_fn
//
//lean:trusted
func mkPIndexFn() error { return x.NewPIndexFn() }

//lean:ensures true
func RunPIndexFn() int {
	err := mkPIndexFn()
	_ = err.Error()
	return N
}

// p_div
//
//lean:trusted
func mkPDiv() error { return x.EPDiv{} }

//lean:ensures true
func RunPDiv() int {
	err := mkPDiv()
	_ = err.Error()
	return N
}

// p_call
//
//lean:trusted
func mkPCall() error { return x.EPCall{} }

//lean:ensures true
func RunPCall() int {
	err := mkPCall()
	_ = err.Error()
	return N
}

// p_repeat
//
//lean:trusted
func mkPRepeat() error { return x.EPRepeat{A: -1} }

//lean:ensures true
func RunPRepeat() int {
	err := mkPRepeat()
	_ = err.Error()
	return N
}

// p_print
//
//lean:trusted
func mkPPrint() error { return x.EPPrint{} }

//lean:ensures true
func RunPPrint() int {
	err := mkPPrint()
	fmt.Println(err)
	return N
}

// x_varread2
//
//lean:trusted
func setXVarread2() { x.TXVarread2 = "xx" }

//lean:requires N == 0
//lean:ensures result == 0
func RunXVarread2() int {
	s := fmt.Sprint(x.EXVarread2{})
	setXVarread2()
	if s != fmt.Sprint(x.EXVarread2{}) {
		return 1
	}
	return N
}
