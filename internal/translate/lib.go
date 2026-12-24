package translate

import "go/types"

// LibRoot is the Lean library of the translations of the standard library
// packages in std/: copies of their Go source with //lean: contracts.
// go2lean translates each one with the root Go2Lean, to
// lean/Go2Lean/Gen/<Module>.lean, and its proofs are in
// lean/Go2Lean/Proofs/<Module>.lean. A call of one of these packages from
// user code is a call of the translation, and its proof uses the proved
// contract: no model is trusted.
const LibRoot = "Go2Lean"

// libPackage is a standard library package that go2lean translates from a
// copy of its source.
type libPackage struct {
	module string             // the Lean module: Go2Lean.Proofs.<module>
	funcs  map[string]libFunc // the functions of the copy
}

// libFunc is a function of a libPackage.
type libFunc struct {
	inout     []int // the slice arguments that it writes
	appendRet bool  // an append function on its first parameter (see appendret.go)
}

// libPackages are the standard library packages in std/, by import path.
// TestLibFuncs checks that the functions are the exported functions of the
// copies.
var libPackages = map[string]libPackage{
	"unicode/utf8": {module: "Utf8", funcs: map[string]libFunc{
		"FullRune": {}, "FullRuneInString": {}, "DecodeRune": {},
		"DecodeRuneInString": {}, "DecodeLastRune": {}, "DecodeLastRuneInString": {},
		"RuneLen": {}, "EncodeRune": {inout: []int{0}}, "AppendRune": {appendRet: true},
		"RuneCount": {}, "RuneCountInString": {}, "RuneStart": {}, "Valid": {},
		"ValidString": {}, "ValidRune": {},
	}},
	"unicode": {module: "Unicode", funcs: map[string]libFunc{
		"IsLetter": {}, "IsDigit": {}, "IsNumber": {}, "IsSpace": {}, "IsUpper": {},
		"IsLower": {}, "IsPrint": {}, "ToUpper": {}, "ToLower": {}, "To": {},
		"IsGraphic": {}, "IsControl": {}, "IsMark": {}, "IsPunct": {}, "IsSymbol": {},
		"IsTitle": {}, "ToTitle": {},
	}},
	"math/bits": {module: "Bits", funcs: map[string]libFunc{
		"LeadingZeros": {}, "LeadingZeros8": {}, "LeadingZeros16": {}, "LeadingZeros32": {},
		"LeadingZeros64": {}, "TrailingZeros": {}, "TrailingZeros8": {}, "TrailingZeros16": {},
		"TrailingZeros32": {}, "TrailingZeros64": {}, "OnesCount": {}, "OnesCount8": {},
		"OnesCount16": {}, "OnesCount32": {}, "OnesCount64": {}, "RotateLeft": {},
		"RotateLeft8": {}, "RotateLeft16": {}, "RotateLeft32": {}, "RotateLeft64": {},
		"Reverse": {}, "Reverse8": {}, "Reverse16": {}, "Reverse32": {}, "Reverse64": {},
		"ReverseBytes": {}, "ReverseBytes16": {}, "ReverseBytes32": {}, "ReverseBytes64": {},
		"Len": {}, "Len8": {}, "Len16": {}, "Len32": {}, "Len64": {}, "Add": {}, "Add32": {},
		"Add64": {}, "Sub": {}, "Sub32": {}, "Sub64": {}, "Mul": {}, "Mul32": {}, "Mul64": {},
	}},
}

// libModel gives the model of a function of a package in std/.
func libModel(fn *types.Func) (stdModel, bool) {
	if fn.Pkg() == nil || fn.Type().(*types.Signature).Recv() != nil {
		return stdModel{}, false
	}
	p, ok := libPackages[fn.Pkg().Path()]
	if !ok {
		return stdModel{}, false
	}
	f, ok := p.funcs[fn.Name()]
	if !ok {
		return stdModel{}, false
	}
	return stdModel{
		lean:      LibRoot + "." + p.module + "." + leanName(fn.Name()),
		inout:     f.inout,
		lib:       p.module,
		appendRet: f.appendRet,
	}, true
}

// useLib records that the generated file must import the translation of a
// package in std/.
func (t *translator) useLib(module string) {
	if t.libs == nil {
		t.libs = map[string]bool{}
	}
	t.libs[module] = true
}

// appendRetOf gives the slice parameter of an append function of the
// package or of a package in std/.
func (t *translator) appendRetOf(fn *types.Func) (int, bool) {
	if i, ok := t.appendRet[fn.Origin()]; ok {
		return i, true
	}
	if m, ok := t.stdModel(fn); ok && m.appendRet {
		return 0, true
	}
	return 0, false
}
