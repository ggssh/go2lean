package translate

import (
	"go/ast"
	"go/types"
	"slices"
)

// An error can hold the memory of a parameter although the body of a trusted
// function has no expression that puts it there (issue #912): the library calls
// a method of the program that gives an error with the memory (MarshalJSON,
// Write), or it keeps an error that it gets and gives it back in another call
// (io.PipeWriter.CloseWithError). The place of the memory is then not known
// (usedLost), so the function is rejected if an error can hold it.

// inError gives use with usedLost if the memory can be in an error or a function
// that a method gives to the library.
func inError(use memUse) memUse {
	if use&usedHidden != 0 {
		use |= usedLost
	}
	return use
}

// leaks tells if the call c of the function fn of the library can put the memory
// of its argument e in an error that go2lean does not follow.
func (b *bodyFlow) leaks(c *ast.CallExpr, fn *types.Func, e ast.Expr) bool {
	t := b.t
	// The error is in a result, or another argument keeps it.
	carries := hiding(t.typeOf(c), func() bool { return true }) || t.interfaceIn(t.typeOf(c))
	args := recvArgs(t, c)
	for _, a := range args {
		carries = carries || a != e && t.interfaceIn(t.typeOf(a))
	}
	if !carries || fn.Pkg().Path() == "errors" {
		return false
	}
	if _, reads := stdReadsOf(fn); !reads && t.holdsError(t.typeOf(e)) && !t.keepsArgs(fn) && !t.modelsCall(c) {
		return true // the library can keep the error
	}
	for _, a := range args {
		if t.interfaceIn(t.typeOf(a)) && t.leakyMethod() {
			return true
		}
		found := false
		t.dynMethods(t.typeOf(a), func(m *types.Func) { found = found || t.leaky(m) })
		if found {
			return true
		}
	}
	return false
}

// leaky tells if m is a method that the library can call and that gives an error
// with the memory of its receiver or of an argument.
func (t *translator) leaky(m *types.Func) bool {
	sig := m.Type().(*types.Signature)
	if !m.Exported() || m.Name() == "Unwrap" || !hiding(sig.Results(), func() bool { return true }) {
		return false
	}
	for i := range allParams(sig) {
		if t.paramUse(m, i)&usedHidden != 0 {
			return true
		}
	}
	return false
}

// leakyMethod tells if the program has a method that is leaky.
func (t *translator) leakyMethod() bool {
	return slices.ContainsFunc(t.allMethods(), t.leaky) || t.importsLeaky()
}

// importsLeaky tells if a package of the program that this one imports has a
// method that is leaky.
func (t *translator) importsLeaky() bool {
	if t.importsLeak == nil {
		leak := slices.ContainsFunc(t.programImports(), func(p *types.Package) bool { return t.depFactsOf(p).leaky })
		t.importsLeak = &leak
	}
	return *t.importsLeak
}

// interfaceIn tells if a value of type ty has a place for a value of the program
// with methods, also in a type of the library (a bufio.Writer has an io.Writer).
func (t *translator) interfaceIn(ty types.Type) bool {
	return t.holdsInterface(ty) || slices.ContainsFunc(t.memPlaces(ty).slots, func(s memSlot) bool { return types.IsInterface(s.ty) })
}
