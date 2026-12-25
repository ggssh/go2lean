package translate

import "regexp"

// LeanReservedNames are the names that the generated Lean writes without a
// namespace and that mean something else than a Go name of one of them
// (issues #390, #549). The model of a package is in `namespace p`, and Lean
// reads a name there as `p.<name>` before it reads the root: a Go function
// `get` hides the `get` of the state monad in `(← get).trace`, a Go type
// `Int64` hides the type that every `int` is, and a Go function `errorsNew`
// hides the library function that `errors.New` is. The first is a type
// error, but the other two can build and then say something else than the
// Go program does (an `int` that is an `int8`), so a Go name of this list is
// written with a prime (`get'`, `Int64'`): leanName does it, for every Go
// name (a type, a function, a variable, a constant, a field, a parameter, a
// type parameter).
//
// Go has no ' in a name, so the mapping stays one to one. The list is the
// names that the generated code uses without a qualifier: the types of the
// Lean prelude and of the library, the functions of the prelude (the state
// monad's get, set, modify; pure, some, none, max, min) and the functions of
// Go2Lean that the translation calls as `errorsNew "x"` after `open Go2Lean`.
// TestLeanReservedNames (cmd/go2lean) resolves each name that the generated
// models of the repository use in Lean and fails if one is not here.
var LeanReservedNames = []string{
	// Types and classes of the prelude.
	"Bool", "DecidableEq",
	"False", "Float", "Float32", "Inhabited", "Int", "Int16", "Int32",
	"Int64", "Int8", "Nat", "Option",
	"Repr", "Thunk", "True", "UInt16", "UInt32", "UInt64",
	"UInt8", "Unit",
	// Types of the library.
	"DefersOk", "Err", "ErrType", "GoIO", "GoM", "GoMap", "GoOrdered", "GoString", "HasStore",
	"HasWorld", "HeapM", "Ptr", "Ref", "Slice", "Store", "World",
	// Functions and constants of the prelude.
	"default", "false", "get", "max", "min", "modify", "none", "pure", "rfl",
	"set", "sizeOf", "some", "throw", "true", "decide", "getModify",
	// Functions of the library.
	"conv", "errorf", "errorfW", "errorfWs", "errorsIs", "errorsNew",
	"errorsSentinel", "floatToInt", "floatToInt16", "floatToInt32", "floatToInt8",
	"floatToUInt16", "floatToUInt32", "floatToUInt64", "floatToUInt8", "fmtArg",
	"fmtErrArg", "fmtOpaque", "goDiv", "goMod", "placeholder", "placeholderOn", "toErr",
	"toErrPtr", "runDefers", "runDefersMayPanic",
}

// LeanNamespaceNames are the names of namespaces that the generated code
// uses as the first part of a name (`Strings.hasPrefix`, `List.replicate`,
// `Std.fmtSprintf`). A Go declaration of one of them does not hide the name:
// Lean looks for `p.Strings.hasPrefix` first and falls back to
// `Strings.hasPrefix` when there is none, so they are not reserved. The matrix
// test tries them as Go names, and TestLeanReservedNames accepts them.
var LeanNamespaceNames = []string{
	"Bufio", "String", "Bytes", "Conc", "Fs", "GoFunc", "Io", "Path", "Strconv", "Strings",
	"Std", "Go2Lean", "Lean", "Init", "Heap", "Exists",
	"Array", "Char", "Decidable", "Eq", "Except", "Fin", "Id", "List", "Nonempty",
	"Or", "And", "Not", "Prod", "Subtype", "Sum",
}

var leanReserved = map[string]bool{}

func init() {
	for _, w := range LeanReservedNames {
		leanReserved[w] = true
	}
}

// binderName is the name of a binder that the translator makes in an
// expression (s0, s1, ... of an update): a Go variable of that name would
// be captured by it, so declare gives it another name.
var binderName = regexp.MustCompile(`^s[0-9]+$`)
