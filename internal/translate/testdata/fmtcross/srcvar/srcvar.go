// Package srcvar prints errors whose Error method reads a variable of the
// package (issues #915, #930). Only the functions with Ok are accepted: the
// others change the variable.
package srcvar

import (
	"fmt"
	"strconv"
	"strings"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

type BadS struct{ X int }

func (BadS) String() string { N++; return "bads" }

// v_write

var tabVWrite = []string{"r", "g"}

type EVWrite struct{ I int }

func (e EVWrite) Error() string { return tabVWrite[e.I] }

func setVWrite() { tabVWrite[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVWrite() int {
	var err error = EVWrite{0}
	setVWrite()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_alias

var tabVAlias = []string{"r", "g"}

type EVAlias struct{ I int }

func (e EVAlias) Error() string { return tabVAlias[e.I] }

//lean:trusted
func setVAlias() { t := tabVAlias; t[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVAlias() int {
	var err error = EVAlias{0}
	setVAlias()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_pass

var tabVPass = []string{"r", "g"}

type EVPass struct{ I int }

func (e EVPass) Error() string { return tabVPass[e.I] }

//lean:trusted
func setVPass(t []string) { t[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVPass() int {
	var err error = EVPass{0}
	setVPass(tabVPass)
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_ret

var tabVRet = []string{"r", "g"}

type EVRet struct{ I int }

func (e EVRet) Error() string { return tabVRet[e.I] }

func getVRet() []string { return tabVRet }

//lean:trusted
func setVRet() { getVRet()[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVRet() int {
	var err error = EVRet{0}
	setVRet()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_addr

var tabVAddr = []string{"r", "g"}

type EVAddr struct{ I int }

func (e EVAddr) Error() string { return tabVAddr[e.I] }

//lean:trusted
func setVAddr() { p := &tabVAddr[0]; *p = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVAddr() int {
	var err error = EVAddr{0}
	setVAddr()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_addr2

var tabVAddr2 = []string{"r", "g"}

type EVAddr2 struct{ I int }

func (e EVAddr2) Error() string { return tabVAddr2[e.I] }

//lean:trusted
func setVAddr2() { p := &tabVAddr2; (*p)[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVAddr2() int {
	var err error = EVAddr2{0}
	setVAddr2()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_array_slice

var tabVArraySlice = [2]string{"r", "g"}

type EVArraySlice struct{ I int }

func (e EVArraySlice) Error() string { return tabVArraySlice[e.I] }

//lean:trusted
func setVArraySlice() { t := tabVArraySlice[:]; t[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVArraySlice() int {
	var err error = EVArraySlice{0}
	setVArraySlice()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_copy

var tabVCopy = []string{"r", "g"}

type EVCopy struct{ I int }

func (e EVCopy) Error() string { return tabVCopy[e.I] }

//lean:trusted
func setVCopy() { copy(tabVCopy, []string{"x"}) }

//lean:requires N == 0
//lean:ensures result == 0
func RunVCopy() int {
	var err error = EVCopy{0}
	setVCopy()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_append

var tabVAppend = []string{"r", "g"}

type EVAppend struct{ I int }

func (e EVAppend) Error() string { return tabVAppend[e.I] }

//lean:trusted
func setVAppend() { _ = append(tabVAppend[:0], "x") }

//lean:requires N == 0
//lean:ensures result == 0
func RunVAppend() int {
	var err error = EVAppend{0}
	setVAppend()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_clear

var tabVClear = []string{"r", "g"}

type EVClear struct{ I int }

func (e EVClear) Error() string { return tabVClear[e.I] }

//lean:trusted
func setVClear() { clear(tabVClear) }

//lean:requires N == 0
//lean:ensures result == 0
func RunVClear() int {
	var err error = EVClear{0}
	setVClear()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_delete

var tabVDelete = map[int]string{0: "r"}

type EVDelete struct{ I int }

func (e EVDelete) Error() string { return tabVDelete[e.I] }

//lean:trusted
func setVDelete() { delete(tabVDelete, 0) }

//lean:requires N == 0
//lean:ensures result == 0
func RunVDelete() int {
	var err error = EVDelete{0}
	setVDelete()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_mapset

var tabVMapset = map[int]string{0: "r"}

type EVMapset struct{ I int }

func (e EVMapset) Error() string { return tabVMapset[e.I] }

//lean:trusted
func setVMapset() { tabVMapset[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVMapset() int {
	var err error = EVMapset{0}
	setVMapset()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_mapalias

var tabVMapalias = map[int]string{0: "r"}

type EVMapalias struct{ I int }

func (e EVMapalias) Error() string { return tabVMapalias[e.I] }

//lean:trusted
func setVMapalias() { m := tabVMapalias; m[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVMapalias() int {
	var err error = EVMapalias{0}
	setVMapalias()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_nested

var tabVNested = [][]string{{"r"}}

type EVNested struct{ I int }

func (e EVNested) Error() string { return tabVNested[0][e.I] }

//lean:trusted
func setVNested() {
	for _, r := range tabVNested {
		r[0] = "x"
	}
}

//lean:requires N == 0
//lean:ensures result == 0
func RunVNested() int {
	var err error = EVNested{0}
	setVNested()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_nested2

var tabVNested2 = [][]string{{"r"}}

type EVNested2 struct{ I int }

func (e EVNested2) Error() string { return tabVNested2[0][e.I] }

//lean:trusted
func setVNested2() { r := tabVNested2[0]; r[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVNested2() int {
	var err error = EVNested2{0}
	setVNested2()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_nested3

var tabVNested3 = map[string][]string{"a": {"r"}}

type EVNested3 struct{ I int }

func (e EVNested3) Error() string { return tabVNested3["a"][e.I] }

//lean:trusted
func setVNested3() {
	for _, r := range tabVNested3 {
		r[0] = "x"
	}
}

//lean:requires N == 0
//lean:ensures result == 0
func RunVNested3() int {
	var err error = EVNested3{0}
	setVNested3()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_struct

type SVStruct struct{ F []string }

var tabVStruct = SVStruct{[]string{"r"}}

type EVStruct struct{ I int }

func (e EVStruct) Error() string { return tabVStruct.F[e.I] }

//lean:trusted
func setVStruct() { s := tabVStruct; s.F[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVStruct() int {
	var err error = EVStruct{0}
	setVStruct()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_struct2

type SVStruct2 struct{ F []string }

var tabVStruct2 = SVStruct2{[]string{"r"}}

type EVStruct2 struct{ I int }

func (e EVStruct2) Error() string { return tabVStruct2.F[e.I] }

//lean:trusted
func setVStruct2() { tabVStruct2.F = []string{"x"} }

//lean:requires N == 0
//lean:ensures result == 0
func RunVStruct2() int {
	var err error = EVStruct2{0}
	setVStruct2()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_shared

var otherVShared = []string{"r"}
var tabVShared = otherVShared

type EVShared struct{ I int }

func (e EVShared) Error() string { return tabVShared[e.I] }

//lean:trusted
func setVShared() { otherVShared[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVShared() int {
	var err error = EVShared{0}
	setVShared()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_shared2

var otherVShared2 = []string{"r"}
var tabVShared2 = [][]string{otherVShared2}

type EVShared2 struct{ I int }

func (e EVShared2) Error() string { return tabVShared2[0][e.I] }

//lean:trusted
func setVShared2() { otherVShared2[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVShared2() int {
	var err error = EVShared2{0}
	setVShared2()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_shared3

var otherVShared3 = []string{"r"}
var tabVShared3 = otherVShared3[:1]

type EVShared3 struct{ I int }

func (e EVShared3) Error() string { return tabVShared3[e.I] }

//lean:trusted
func setVShared3() { otherVShared3[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVShared3() int {
	var err error = EVShared3{0}
	setVShared3()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_func

var otherVFunc = []string{"r"}

func mkVFunc() []string { return otherVFunc }

var tabVFunc = mkVFunc()

type EVFunc struct{ I int }

func (e EVFunc) Error() string { return tabVFunc[e.I] }

//lean:trusted
func setVFunc() { otherVFunc[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVFunc() int {
	var err error = EVFunc{0}
	setVFunc()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_opassign

var tabVOpassign = "r"

type EVOpassign struct{ I int }

func (e EVOpassign) Error() string { return tabVOpassign }

func setVOpassign() { tabVOpassign += "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVOpassign() int {
	var err error = EVOpassign{0}
	setVOpassign()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_inc

var tabVInc = 1

type EVInc struct{ I int }

func (e EVInc) Error() string { return strconv.Itoa(tabVInc) }

func setVInc() { tabVInc++ }

//lean:requires N == 0
//lean:ensures result == 0
func RunVInc() int {
	var err error = EVInc{0}
	setVInc()
	s := fmt.Sprintf("%v", err)
	if s != "1" {
		return 1
	}
	return 0
}

// v_rangeassign

var tabVRangeassign = [1]string{"r"}

type EVRangeassign struct{ I int }

func (e EVRangeassign) Error() string { return tabVRangeassign[e.I] }

//lean:trusted
func setVRangeassign() {
	for _, tabVRangeassign[0] = range []string{"x"} {
	}
}

//lean:requires N == 0
//lean:ensures result == 0
func RunVRangeassign() int {
	var err error = EVRangeassign{0}
	setVRangeassign()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_swap

var tabVSwap = []string{"r", "g"}

type EVSwap struct{ I int }

func (e EVSwap) Error() string { return tabVSwap[e.I] }

//lean:trusted
func setVSwap() { tabVSwap[0], tabVSwap[1] = tabVSwap[1], tabVSwap[0] }

//lean:requires N == 0
//lean:ensures result == 0
func RunVSwap() int {
	var err error = EVSwap{0}
	setVSwap()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_method

type SVMethod struct{ F string }

func (s *SVMethod) Set() { s.F = "x" }

var tabVMethod = SVMethod{"r"}

type EVMethod struct{ I int }

func (e EVMethod) Error() string { return tabVMethod.F }

//lean:trusted
func setVMethod() { tabVMethod.Set() }

//lean:requires N == 0
//lean:ensures result == 0
func RunVMethod() int {
	var err error = EVMethod{0}
	setVMethod()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_methodval

type SVMethodval struct{ F string }

func (s *SVMethodval) Set() { s.F = "x" }

var tabVMethodval = SVMethodval{"r"}

type EVMethodval struct{ I int }

func (e EVMethodval) Error() string { return tabVMethodval.F }

//lean:trusted
func setVMethodval() { f := tabVMethodval.Set; f() }

//lean:requires N == 0
//lean:ensures result == 0
func RunVMethodval() int {
	var err error = EVMethodval{0}
	setVMethodval()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_method_elem

type SVMethodElem struct{ F string }

func (s *SVMethodElem) Set() { s.F = "x" }

var tabVMethodElem = []SVMethodElem{{"r"}}

type EVMethodElem struct{ I int }

func (e EVMethodElem) Error() string { return tabVMethodElem[0].F }

//lean:trusted
func setVMethodElem() { tabVMethodElem[0].Set() }

//lean:requires N == 0
//lean:ensures result == 0
func RunVMethodElem() int {
	var err error = EVMethodElem{0}
	setVMethodElem()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_method_value

type SVMethodValue []string

func (s SVMethodValue) Set() { s[0] = "x" }

var tabVMethodValue = SVMethodValue{"r"}

type EVMethodValue struct{ I int }

func (e EVMethodValue) Error() string { return tabVMethodValue[e.I] }

//lean:trusted
func setVMethodValue() { tabVMethodValue.Set() }

//lean:requires N == 0
//lean:ensures result == 0
func RunVMethodValue() int {
	var err error = EVMethodValue{0}
	setVMethodValue()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_embedded

type SVEmbedded struct{ F string }

func (s *SVEmbedded) Set() { s.F = "x" }

type OVEmbedded struct{ SVEmbedded }

var tabVEmbedded = OVEmbedded{SVEmbedded{"r"}}

type EVEmbedded struct{ I int }

func (e EVEmbedded) Error() string { return tabVEmbedded.F }

//lean:trusted
func setVEmbedded() { tabVEmbedded.Set() }

//lean:requires N == 0
//lean:ensures result == 0
func RunVEmbedded() int {
	var err error = EVEmbedded{0}
	setVEmbedded()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_init

var tabVInit = []string{"r", "g"}

type EVInit struct{ I int }

func (e EVInit) Error() string { return tabVInit[e.I] }

func init() { tabVInit[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVInit() int {
	var err error = EVInit{0}

	s := fmt.Sprintf("%v", err)
	if s != "x" {
		return 1
	}
	return 0
}

// v_init2

var tabVInit2 = "r"

type EVInit2 struct{ I int }

func (e EVInit2) Error() string { return tabVInit2 }

func init() { tabVInit2 = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVInit2() int {
	var err error = EVInit2{0}

	s := fmt.Sprintf("%v", err)
	if s != "x" {
		return 1
	}
	return 0
}

// v_conv

type LVConv []string

var tabVConv = []string{"r"}

type EVConv struct{ I int }

func (e EVConv) Error() string { return tabVConv[e.I] }

//lean:trusted
func setVConv() { l := LVConv(tabVConv); l[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVConv() int {
	var err error = EVConv{0}
	setVConv()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_send

var tabVSend = []string{"r", "g"}

type EVSend struct{ I int }

func (e EVSend) Error() string { return tabVSend[e.I] }

//lean:trusted
func setVSend() { c := make(chan []string, 1); c <- tabVSend; (<-c)[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVSend() int {
	var err error = EVSend{0}
	setVSend()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_lit

var tabVLit = []string{"r", "g"}

type EVLit struct{ I int }

func (e EVLit) Error() string { return tabVLit[e.I] }

//lean:trusted
func setVLit() { x := [][]string{tabVLit}; x[0][0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVLit() int {
	var err error = EVLit{0}
	setVLit()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_any

var tabVAny = []string{"r", "g"}

type EVAny struct{ I int }

func (e EVAny) Error() string { return tabVAny[e.I] }

//lean:trusted
func setVAny() { var x any = tabVAny; x.([]string)[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVAny() int {
	var err error = EVAny{0}
	setVAny()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_ptrarr

var tabVPtrarr = [1]string{"r"}

type EVPtrarr struct{ I int }

func (e EVPtrarr) Error() string { return tabVPtrarr[e.I] }

//lean:trusted
func setVPtrarr() {
	for i := range &tabVPtrarr {
		p := &tabVPtrarr
		p[i] = "x"
	}
}

//lean:requires N == 0
//lean:ensures result == 0
func RunVPtrarr() int {
	var err error = EVPtrarr{0}
	setVPtrarr()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_pointer

var tabVPointer = &[1]string{"r"}

type EVPointer struct{ I int }

func (e EVPointer) Error() string { return tabVPointer[e.I] }

//lean:trusted
func setVPointer() { p := tabVPointer; p[0] = "x" }

//lean:requires N == 0
//lean:ensures result == 0
func RunVPointer() int {
	var err error = EVPointer{0}
	setVPointer()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_closure

var tabVClosure = "r"

type EVClosure struct{ I int }

func (e EVClosure) Error() string { return tabVClosure }

//lean:trusted
func setVClosure() { func() { tabVClosure = "x" }() }

//lean:requires N == 0
//lean:ensures result == 0
func RunVClosure() int {
	var err error = EVClosure{0}
	setVClosure()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// v_builder

var tabVBuilder strings.Builder

type EVBuilder struct{ I int }

func (e EVBuilder) Error() string { return tabVBuilder.String() }

//lean:trusted
func setVBuilder() { tabVBuilder.WriteString("x") }

//lean:requires N == 0
//lean:ensures result == 0
func RunVBuilder() int {
	var err error = EVBuilder{0}
	setVBuilder()
	s := fmt.Sprintf("%v", err)
	if s != "" {
		return 1
	}
	return 0
}

// v_reassign_multi

var tabVReassignMulti, twoVReassignMulti = "r", "g"

type EVReassignMulti struct{ I int }

func (e EVReassignMulti) Error() string { return tabVReassignMulti }

//lean:trusted
func setVReassignMulti() { tabVReassignMulti, twoVReassignMulti = twoVReassignMulti, tabVReassignMulti }

//lean:requires N == 0
//lean:ensures result == 0
func RunVReassignMulti() int {
	var err error = EVReassignMulti{0}
	setVReassignMulti()
	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// ok_v_table

var tabOkVTable = []string{"r", "g"}

type EOkVTable struct{ I int }

func (e EOkVTable) Error() string { return tabOkVTable[e.I] }

//lean:ensures true
func RunOkVTable() int {
	var err error = EOkVTable{0}

	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// ok_v_map

var tabOkVMap = map[int]string{0: "r"}

type EOkVMap struct{ I int }

func (e EOkVMap) Error() string { return tabOkVMap[e.I] }

//lean:ensures true
func RunOkVMap() int {
	var err error = EOkVMap{0}

	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// ok_v_len

var tabOkVLen = []string{"r", "g"}

func LenOkVLen() int { return len(tabOkVLen) }

type EOkVLen struct{ I int }

func (e EOkVLen) Error() string { return tabOkVLen[e.I%len(tabOkVLen)] }

//lean:ensures true
func RunOkVLen() int {
	var err error = EOkVLen{0}

	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// ok_v_const

var tabOkVConst = "r"

type EOkVConst struct{ I int }

func (e EOkVConst) Error() string { return tabOkVConst }

//lean:ensures true
func RunOkVConst() int {
	var err error = EOkVConst{0}

	s := fmt.Sprintf("%v", err)
	if s != "r" {
		return 1
	}
	return 0
}

// ok_v_stringer

const namesOkVStringer = "redgreen"

var indexOkVStringer = [...]uint8{0, 3, 8}

type EOkVStringer struct{ I int }

func (e EOkVStringer) Error() string {
	return namesOkVStringer[indexOkVStringer[e.I]:indexOkVStringer[e.I+1]]
}

//lean:ensures true
func RunOkVStringer() int {
	var err error = EOkVStringer{0}

	s := fmt.Sprintf("%v", err)
	if s != "red" {
		return 1
	}
	return 0
}
