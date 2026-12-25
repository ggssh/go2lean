package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// The output, process and synchronisation functions (lean/Go2Lean/Sys.lean).
//
// Output is an effect that a proof does not depend on: the model of a
// function that writes does nothing. So the call is a statement, and the
// translator rejects a use of its results (the count and the error). os.Exit
// and log.Fatal end the program (GoError.exit), which //lean:may_panic
// permits. os.Getenv, the flag values and time.Now are inputs that the model
// does not know. sync.Mutex and sync.RWMutex have no state: in code that is
// not a //lean:system function there is one goroutine.

// sysKind is the kind of a model of Sys.lean.
type sysKind int

const (
	sysValue sysKind = iota // the call has results that the model gives
	sysStmt                 // the call is a statement: the model gives no result
)

// sysNamed gives the package path and the name of a named type, or of the
// type that a pointer points to.
func sysNamed(ty types.Type) (path, name string, ptr bool) {
	ty = types.Unalias(ty)
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
		ptr = true
	}
	n, ok := ty.(*types.Named)
	if !ok || n.Obj().Pkg() == nil {
		return "", "", false
	}
	return n.Obj().Pkg().Path(), n.Obj().Name(), ptr
}

// sysCompare says why == and != on an io.Writer, an io.Reader or a pointer such as
// *os.File have no model, or gives "" for other types. The model has a name or an
// opaque value for each of them, not an address, and no nil.
func (t *translator) sysCompare(e *ast.BinaryExpr) string {
	withNil := isNil(t.info, e.X) || isNil(t.info, e.Y)
	ptr := ""
	for _, x := range []ast.Expr{e.X, e.Y} {
		ty := t.info.Types[x].Type
		name := types.TypeString(ty, t.qualifier)
		switch path, n, _ := sysNamed(ty); {
		case path == "io" && (n == "Writer" || n == "Reader") && types.IsInterface(ty):
			if withNil {
				return "comparison of " + name + " with nil (the model does not know if a value of the type is nil)"
			}
			return "comparison of " + name + " with another value (Go compares the types and the addresses, and panics on some types: the model has neither)"
		case isSysPtr(ty) && ptr == "":
			ptr = name
		}
	}
	switch {
	case ptr == "":
		return ""
	case withNil:
		return "comparison of " + ptr + " with nil (the model has no nil " + ptr + ")"
	}
	return "comparison of two values of type " + ptr + " (the model has no address of them)"
}

// sysType gives the Lean type of a type of sync, io, os or time that the
// models have, or ok false.
func sysType(ty types.Type) (string, bool) {
	path, name, ptr := sysNamed(ty)
	switch path + "." + name {
	case "sync.Mutex":
		if !ptr {
			return "Go2Lean.Mutex", true
		}
	case "sync.RWMutex":
		if !ptr {
			return "Go2Lean.RWMutex", true
		}
	case "sync/atomic.Int64":
		if !ptr {
			return "Int64", true
		}
	case "sync/atomic.Int32":
		if !ptr {
			return "Int32", true
		}
	case "sync/atomic.Uint64":
		if !ptr {
			return "UInt64", true
		}
	case "sync/atomic.Uint32":
		if !ptr {
			return "UInt32", true
		}
	case "sync/atomic.Bool":
		if !ptr {
			return "Bool", true
		}
	case "sync.Map":
		if !ptr {
			return "(Go2Lean.SyncMap GoAny)", true
		}
	case "flag.FlagSet":
		if !ptr {
			return "Go2Lean.FlagSet", true
		}
	case "regexp.Regexp":
		if !ptr {
			return "Go2Lean.Regexp", true
		}
	case "bufio.Scanner":
		if !ptr {
			return "Go2Lean.Scanner", true
		}
	case "reflect.Value":
		if !ptr {
			return "Go2Lean.Reflect.Value", true
		}
	case "reflect.Type":
		if !ptr {
			return "(Option Go2Lean.Reflect.Ty)", true
		}
	case "reflect.Kind":
		if !ptr {
			return "UInt64", true
		}
	case "reflect.StructTag":
		if !ptr {
			return "GoString", true
		}
	case "math/big.Int":
		if !ptr {
			return "Go2Lean.BigInt", true
		}
	case "net/url.URL":
		if !ptr {
			return "Go2Lean.URL", true
		}
	case "net/url.Userinfo":
		if !ptr {
			return "Go2Lean.Userinfo", true
		}
	case "net/url.Values":
		// A map from a string to a slice of strings, used through its methods only (urlvalues.go).
		if !ptr {
			return "Go2Lean.UrlValues", true
		}
	case "time.Time":
		if !ptr {
			return "Go2Lean.Time", true
		}
	case "time.Duration":
		if !ptr {
			return "Go2Lean.Duration", true
		}
	case "time.Month":
		if !ptr {
			return "Go2Lean.Month", true
		}
	case "time.Weekday":
		if !ptr {
			return "Go2Lean.Weekday", true
		}
	case "time.Location":
		if ptr {
			return "Go2Lean.Location", true
		}
	case "strings.Builder":
		if !ptr {
			return "Go2Lean.Builder", true
		}
	case "bytes.Buffer":
		if !ptr {
			return "Go2Lean.Buffer", true
		}
	case "strings.Reader", "bytes.Reader":
		if !ptr {
			return "Go2Lean.StrReader", true
		}
	case "strings.Replacer":
		if !ptr {
			return "Go2Lean.Replacer", true
		}
	case "io.Writer":
		if !ptr {
			return "Go2Lean.Writer", true
		}
	case "io.Reader":
		if !ptr {
			return "Go2Lean.Reader", true
		}
	case "os.File":
		if ptr {
			return "Go2Lean.File", true
		}
	case "log.Logger":
		if ptr {
			return "Go2Lean.Logger", true
		}
	case "sync.Once":
		if !ptr {
			return "Go2Lean.Once", true
		}
	case "io/fs.FileInfo":
		if !ptr {
			return "Go2Lean.FileInfo", true
		}
	case "net.Interface":
		if !ptr {
			return "Go2Lean.NetInterface", true
		}
	case "net.Flags":
		if !ptr {
			return "UInt64", true
		}
	case "encoding/csv.Reader":
		// The string that the first Read parses (csv.go).
		if ptr {
			return "GoString", true
		}
	case "encoding/csv.Writer":
		// The bytes go to the buffer at each Write (csv.go).
		if ptr {
			return "Unit", true
		}
	case "net.IP", "net.IPMask":
		// The bytes only (netip.go).
		if !ptr {
			return "(Slice UInt8)", true
		}
	case "net.IPNet":
		if !ptr {
			return "Go2Lean.IPNet", true
		}
	}
	return "", false
}

// isNetInterface reports whether ty is net.Interface or a pointer to it.
func isNetInterface(ty types.Type) bool {
	if p, ok := ty.Underlying().(*types.Pointer); ok {
		ty = p.Elem()
	}
	path, name, ptr := sysNamed(ty)
	return !ptr && path == "net" && name == "Interface"
}

// isSysPtr tells if a type is *os.File, which the model has as a value that
// is never nil.
func isSysPtr(ty types.Type) bool {
	if _, ok := ty.Underlying().(*types.Pointer); !ok {
		return false
	}
	_, ok := sysType(ty)
	return ok
}

// sysVar translates os.Stdin, os.Stdout and os.Stderr.
func (t *translator) sysVar(e *ast.SelectorExpr) (string, bool) {
	if _, isSel := t.info.Selections[e]; isSel {
		return "", false
	}
	obj, ok := t.info.Uses[e.Sel].(*types.Var)
	if ok && obj.Pkg() != nil && obj.Pkg().Path() == "time" {
		switch obj.Name() {
		case "UTC":
			return "Go2Lean.Location.utc", true
		case "Local":
			return "Go2Lean.Location.localZone", true
		}
		return "", false
	}
	if ok && obj.Pkg() != nil && obj.Pkg().Path() == "crypto/rand" && obj.Name() == "Reader" {
		// crypto/rand.Reader is an io.Reader input (issue #439): like the Reader
		// of os.Stdin, the model does not know its bytes. Each read has a new
		// tick (Std.readerReadFull, Std.readerRead), so a proof can say nothing
		// of the bytes, nor equate two reads. Go's rand.Reader is a variable that
		// a program can set: sysVar is for a read, and an assignment to it is
		// rejected (see assignTarget).
		return "(default : Go2Lean.Reader)", true
	}
	if !ok || obj.Pkg() == nil || obj.Pkg().Path() != "os" {
		return "", false
	}
	switch obj.Name() {
	case "Stdin", "Stdout", "Stderr":
		return "Go2Lean.File." + strings.ToLower(obj.Name()), true
	case "Args":
		return "Go2Lean.osArgs", true
	}
	return "", false
}

// asSink translates a value as an io.Writer ("Writer") or an io.Reader
// ("Reader"): an io.Writer, or the *os.File of os.Stdout and os.Stderr.
func (f *funcCtx) asSink(e ast.Expr, kind string) string {
	t := f.t
	if isNil(t.info, e) {
		return t.unsupported(e, "nil as an io."+kind+" (the model has no nil io."+kind+")")
	}
	ty := t.info.Types[e].Type
	path, name, ptr := sysNamed(ty)
	switch {
	case path == "io" && name == kind && !ptr:
		return f.value(e)
	case path == "os" && name == "File" && ptr:
		return "(Go2Lean.File." + strings.ToLower(kind) + " " + atom(f.value(e)) + ")"
	}
	if kind == "Reader" && t.freshReader(e) {
		// A new reader that nothing else has: no other code can see what is read, and the
		// model does not know the bytes.
		return "(Go2Lean.readerOf " + atom(f.value(e)) + ")"
	}
	if typ, _, ok := stateNamed(ty); ok {
		if kind == "Reader" && (typ == "Buffer" || typ == "StrReader") {
			return t.unsupported(e, "a bytes.Buffer, strings.Reader or bytes.Reader that has a name, as an io.Reader (a read changes it, and the model cannot give the change back through an interface: use a new reader, such as strings.NewReader(s), or the argument of io.ReadAll or io.Copy, or read it with its own methods)")
		}
		return t.unsupported(e, "a strings.Builder or a bytes.Buffer as an io."+kind+" (only as the first argument of fmt.Fprint, Fprintln and Fprintf: the effect of another call on the buffer would be lost)")
	}
	return t.unsupported(e, "a value of the type "+types.TypeString(ty, t.qualifier)+" as an io."+kind+" (only os.Stdout, os.Stderr, os.Stdin and an io."+kind+" parameter)")
}

// opaqueReader tells if e is an io.Reader whose Read the program supplies, and the model does
// not know: a parameter, a variable, a field or the result of a call. Its Read can panic or
// exit, so its calls go through the outcome models (Std.readerReadResult, readerReadFullResult and
// ioReadAllResult, issue #593). Known
// readers are a new strings.Reader, bytes.Reader or bytes.Buffer, an *os.File (os.Stdin) and
// crypto/rand.Reader: their Read does not panic.
func (t *translator) opaqueReader(e ast.Expr) bool {
	e = ast.Unparen(e)
	if t.freshReader(e) {
		return false
	}
	if sel, ok := e.(*ast.SelectorExpr); ok {
		if obj, ok := t.info.Uses[sel.Sel].(*types.Var); ok && obj.Pkg() != nil &&
			obj.Pkg().Path() == "crypto/rand" && obj.Name() == "Reader" {
			return false
		}
	}
	ty := t.info.Types[e].Type
	if ty == nil {
		return false
	}
	path, name, ptr := sysNamed(ty)
	return path == "io" && name == "Reader" && !ptr
}

// sinkType gives "Writer" or "Reader" if a type is io.Writer or io.Reader.
func sinkType(ty types.Type) string {
	path, name, ptr := sysNamed(ty)
	if path == "io" && !ptr && (name == "Writer" || name == "Reader") {
		return name
	}
	return ""
}

// sysOutArgs translates the arguments of a function that writes to the
// system or to an opaque writer (for a buffer, whose text the program can
// read, see fmtArgs and issue #790). The text is not in the model, so an argument of any type that the translator knows is
// permitted; it is still evaluated, because it can panic.
func (f *funcCtx) sysOutArgs(args []ast.Expr) string {
	t := f.t
	var out []string
	for _, a := range args {
		if isNil(t.info, a) {
			out = append(out, "fmtOpaque ()")
			continue
		}
		at := types.Default(t.info.Types[a].Type)
		if !isError(at) && t.errTypeOf(at) != nil {
			at = types.Universe.Lookup("error").Type()
		}
		if isError(at) {
			out = append(out, "fmtErrArg "+atom(f.valueAs(a, at)))
			continue
		}
		if b, ok := types.Unalias(at).(*types.Basic); ok && (isInteger(b) || isString(b) || isBool(b) || isFloat(b)) {
			out = append(out, "fmtArg \""+types.Typ[b.Kind()].Name()+"\" "+f.fmtValue(a, at))
			continue
		}
		out = append(out, "fmtOpaque "+atom(f.value(a)))
	}
	return "[" + strings.Join(out, ", ") + "]"
}

// sysCall translates a call of a model of Sys.lean to a GoM term (a GoIO
// term for an input: see inputs.go), or gives ok false if c is not a call
// of one.
func (f *funcCtx) sysCall(c *ast.CallExpr) (term string, kind sysKind, ok bool) {
	term, kind, ok = f.sysCallTerm(c)
	if ok && f.t.inputCall(c) {
		f.needIO(c)
	}
	return term, kind, ok
}

func (f *funcCtx) sysCallTerm(c *ast.CallExpr) (term string, kind sysKind, ok bool) {
	t := f.t
	if t.stateOpOf(c) != nil {
		return "", 0, false // a buffer or a builder: state.go
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil {
		return "", 0, false
	}
	sig := fn.Type().(*types.Signature)
	path := fn.Pkg().Path()
	// The type checker uses the current package's short name as its path.
	if path == "flag" && fn.Pkg() == t.pkg {
		return "", 0, false
	}
	name := fn.Name()
	if s, ok := f.bigCall(c); ok {
		return s, sysValue, true
	}
	if s, ok := f.reflectCall(c); ok {
		return s, sysValue, true
	}
	if sig.Recv() == nil {
		switch path + "." + name {
		case "math/big.NewInt":
			return f.bigNewInt(c), sysValue, true
		case "fmt.Fprintf", "fmt.Fprint", "fmt.Fprintln":
			// The count and the error are the outcome of a fresh call, and the
			// writer or a formatting method can panic or exit, even if the
			// results are dropped (issues #462, #583): an input, in GoIO.
			// With no operands Go still calls Write.
			return f.outputCall(c, path, name+"Result"), sysValue, true
		case "log.Print", "log.Println", "log.Printf", "log.Fatal", "log.Fatalln", "log.Fatalf",
			"log.Panic", "log.Panicln", "log.Panicf":
			// The writer of the log can panic in Write, before Fatal exits or
			// Panic panics (issues #462, #606): an outcome in GoIO, no result.
			return f.outputCall(c, path, name+"Result"), sysStmt, true
		case "log.Writer":
			return "Std.logWriter", sysValue, true
		case "fmt.Print", "fmt.Println", "fmt.Printf":
			return f.outputCall(c, path, name), sysStmt, true
		case "log.SetFlags", "log.SetPrefix":
			return "Std.log" + name + " " + atom(f.valueAs(c.Args[0], sig.Params().At(0).Type())), sysStmt, true
		case "log.SetOutput":
			return "Std.logSetOutput " + atom(f.asSink(c.Args[0], "Writer")), sysStmt, true
		case "log.New":
			return "Std.logNew " + atom(f.asSink(c.Args[0], "Writer")) + " " + atom(f.valueAs(c.Args[1], sig.Params().At(1).Type())) +
				" " + atom(f.valueAs(c.Args[2], sig.Params().At(2).Type())), sysValue, true
		case "log.Default":
			return "Std.logDefault", sysValue, true
		case "io.WriteString":
			return "Std.writerWriteStringResult " + atom(f.asSink(c.Args[0], "Writer")) + " " + atom(f.valueAs(c.Args[1], types.Typ[types.String])), sysValue, true
		case "io.ReadAll":
			if t.freshReader(c.Args[0]) {
				if _, typ, _, ok := t.concreteReader(c.Args[0]); ok {
					return "Std." + strings.ToLower(typ[:1]) + typ[1:] + "ReadAllFresh " + atom(f.value(c.Args[0])), sysValue, true
				}
			}
			if t.opaqueReader(c.Args[0]) {
				return "Std.ioReadAllResult " + atom(f.asSink(c.Args[0], "Reader")), sysValue, true
			}
			return "Std.ioReadAll " + atom(f.asSink(c.Args[0], "Reader")), sysValue, true
		case "os.Open", "os.Create", "os.ReadFile", "os.Stat", "os.Remove":
			return "Std.os" + name + " " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "os.OpenFile":
			f.constArgs(c, 1, 2)
			return "Std.osOpenFile " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "os.Mkdir", "os.MkdirAll":
			f.constArgs(c, 1)
			return "Std.os" + name + " " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "os.WriteFile":
			f.constArgs(c, 2)
			return "Std.osWriteFile " + atom(f.valueAs(c.Args[0], types.Typ[types.String])) + " " + atom(f.valueAs(c.Args[1], sig.Params().At(1).Type())), sysValue, true
		case "encoding/csv.NewReader":
			if src, ok := t.csv.newReaders[c]; ok {
				if src.str != nil {
					return "pure " + atom(f.valueAs(src.str, types.Typ[types.String])), sysValue, true
				}
				return "pure (GoString.ofSlice (← Ptr.get " + atom(f.value(src.rd)) + ").data)", sysValue, true
			}
		case "encoding/csv.NewWriter":
			if t.csv.newWriters[c] {
				return "pure ()", sysValue, true
			}
		case "encoding/json.Marshal":
			if shape := t.json.marshal[c]; shape != "" {
				return "Std.jsonMarshal" + shape + " " + atom(f.value(c.Args[0])), sysValue, true
			}
			if method := t.json.marshalText[c]; method != nil {
				return f.jsonMarshalTextTerm(c, method), sysValue, true
			}
		case "net.ParseIP":
			return "Std.netParseIP " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "net.ParseCIDR":
			return "Std.netParseCIDR " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "net.IPv4Mask":
			s := "Std.netIPv4Mask"
			for _, a := range c.Args {
				s += " " + atom(f.valueAs(a, types.Typ[types.Uint8]))
			}
			return s, sysValue, true
		case "net.Interfaces":
			// An input (issue #439): each call has a new tick (Std.netInterfaces).
			return "Std.netInterfaces", sysValue, true
		case "os.Getwd", "os.Getuid", "os.Getgid", "os.Environ", "flag.Args", "flag.NArg":
			if name == "Environ" {
				f.envRead(c)
			}
			return "Std." + strings.ToLower(path) + name, sysValue, true
		case "path/filepath.Abs":
			// A relative path reads the working directory: an input (GoIO).
			// An absolute path is cleaned and reads nothing (FilepathAbs.lean).
			return "Std.filepathAbs " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "flag.NewFlagSet":
			// ErrorHandling affects parsing only. A constant cannot panic.
			if len(c.Args) != 2 {
				return t.unsupported(c, "multiple results as arguments to flag.NewFlagSet"), sysValue, true
			}
			if t.info.Types[c.Args[1]].Value == nil {
				return t.unsupported(c.Args[1], "a nonconstant error handling policy for flag.NewFlagSet"), sysValue, true
			}
			return "Std.flagNewFlagSet " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "flag.Arg":
			return "Std.flagArg " + atom(f.valueAs(c.Args[0], types.Typ[types.Int])), sysValue, true
		case "os.LookupEnv":
			f.envRead(c)
			return "Std.osLookupEnv " + atom(f.value(c.Args[0])), sysValue, true
		case "os.Setenv", "os.Unsetenv":
			f.envSet = true
			s := "Std.os" + name
			for i, a := range c.Args {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return s, sysValue, true
		case "os.Exit":
			return "Std.osExit " + atom(f.valueAs(c.Args[0], types.Typ[types.Int])), sysStmt, true
		case "os.Getenv":
			f.envRead(c)
			return "Std.osGetenv " + atom(f.value(c.Args[0])), sysValue, true
		case "io.Copy":
			return "Std.ioCopyResult " + atom(f.asSink(c.Args[0], "Writer")) + " " + atom(f.asSink(c.Args[1], "Reader")), sysValue, true
		case "log.Flags", "log.Prefix":
			// Another goroutine can call SetFlags or SetPrefix: an input.
			return "Std.log" + name, sysValue, true
		case "flag.NFlag":
			return "Std.flagNFlag", sysValue, true
		case "flag.Parse":
			return "Std.flagParse", sysStmt, true
		case "flag.String", "flag.Int", "flag.Bool", "flag.Duration":
			s := "Std.flag" + name
			for i, a := range c.Args {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return s, sysValue, true
		case "time.Now":
			return "Std.timeNow", sysValue, true
		case "time.Date":
			s := "Std.timeDateNew"
			for i, a := range c.Args {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return s, sysValue, true
		case "time.Parse", "time.ParseDuration":
			s := "Std.time" + name
			for i, a := range c.Args {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return s, sysValue, true
		case "net/url.ParseQuery":
			return "Std.urlParseQuery " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
		case "net/url.Parse", "net/url.QueryEscape", "net/url.PathEscape", "net/url.QueryUnescape",
			"net/url.PathUnescape", "net/url.User", "net/url.UserPassword":
			s := "Std.url" + name
			for i, a := range c.Args {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return s, sysValue, true
		case "regexp.Compile", "regexp.MustCompile", "regexp.MatchString", "regexp.QuoteMeta":
			f.t.checkRegexpPattern(c.Args[0])
			fn := name
			if name == "MatchString" {
				fn = "MatchStringPat"
			}
			s := "Std.regexp" + fn
			for i, a := range c.Args {
				s += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return s, sysValue, true
		case "time.Since", "time.Until":
			return "Std.time" + name + " " + atom(f.value(c.Args[0])), sysValue, true
		case "time.Sleep":
			return "Std.timeSleep " + atom(f.value(c.Args[0])), sysStmt, true
		case "time.Unix", "time.UnixMilli", "time.UnixMicro":
			term := "Std.timeFrom" + name
			for i, a := range c.Args {
				term += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
			}
			return term, sysValue, true
		}
		return "", 0, false
	}
	sel, isSel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !isSel {
		return "", 0, false
	}
	rpath, rname, _ := sysNamed(sig.Recv().Type())
	switch rpath + "." + rname + "." + name {
	case "flag.FlagSet.Lookup":
		if len(t.info.Selections[sel].Index()) > 1 || !f.flagLookupAllowed(c) {
			return t.unsupported(c, "flag.FlagSet.Lookup outside a nil check or read-only metadata access"), sysValue, true
		}
		return "Std.flagSetLookup " + atom(f.valueRecv(sel)) + " " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
	case "flag.FlagSet.Name", "flag.FlagSet.Parsed", "flag.FlagSet.NFlag", "flag.FlagSet.NArg", "flag.FlagSet.Args", "flag.FlagSet.Arg":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted flag.FlagSet method"), sysValue, true
		}
		if name == "Arg" {
			// Negative indices do not dereference even a nil receiver.
			x := f.value(sel.X)
			if _, ptr := t.info.Types[sel.X].Type.Underlying().(*types.Pointer); !ptr {
				x = "some " + atom(x)
			}
			return "Std.flagSetArg " + atom(x) + " " + atom(f.valueAs(c.Args[0], types.Typ[types.Int])), sysValue, true
		}
		return "Std.flagSet" + name + " " + atom(f.valueRecv(sel)), sysValue, true
	case "encoding/csv.Reader.Read":
		if t.csv.reads[c] {
			return "Std.csvRead " + atom(f.value(sel.X)), sysValue, true
		}
	case "encoding/csv.Writer.Flush":
		if t.csv.flushes[c] {
			return "pure ()", sysStmt, true
		}
	case "net.IP.String", "net.IP.To4", "net.IPMask.String":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		fn := name
		if rname == "IPMask" {
			fn = "MaskString"
		}
		return "Std.netIP" + fn + " " + atom(f.value(sel.X)), sysValue, true
	case "net.IPNet.String":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		// A nil *IPNet has the text <nil>. Go takes the address of a value.
		recv := f.value(sel.X)
		if !t.isPointer(sel.X) {
			recv = "some " + atom(recv)
		}
		return "Std.netIPNetString " + atom(recv), sysValue, true
	case "io.Writer.Write", "os.File.Write":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted Write method"), sysStmt, true
		}
		return "Std.writerWriteResult " + atom(f.asSink(sel.X, "Writer")) + " " + atom(f.valueAs(c.Args[0], sig.Params().At(0).Type())), sysValue, true
	case "os.File.Close", "os.File.Sync":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		return "Std.file" + name + " " + atom(f.asFile(sel.X)), sysValue, true
	case "os.File.WriteString", "io.StringWriter.WriteString":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted WriteString method"), sysStmt, true
		}
		return "Std.writerWriteStringResult " + atom(f.asSink(sel.X, "Writer")) + " " + atom(f.valueAs(c.Args[0], types.Typ[types.String])), sysValue, true
	case "io/fs.FileInfo.Name", "io/fs.FileInfo.Size", "io/fs.FileInfo.IsDir":
		return "Std.fileInfo" + name + " " + atom(f.value(sel.X)), sysValue, true
	case "log.Logger.Print", "log.Logger.Println", "log.Logger.Printf", "log.Logger.Fatal", "log.Logger.Fatalln",
		"log.Logger.Fatalf", "log.Logger.Panic", "log.Logger.Panicln", "log.Logger.Panicf":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysStmt, true
		}
		return f.loggerCall(c, sel, name), sysStmt, true
	case "log.Logger.Writer":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted Writer method"), sysValue, true
		}
		return "Std.loggerWriter " + atom(f.value(sel.X)), sysValue, true
	case "log.Logger.Flags", "log.Logger.Prefix":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		return "Std.logger" + name + " " + atom(f.value(sel.X)), sysValue, true
	case "log.Logger.SetFlags", "log.Logger.SetPrefix":
		return "Std.logger" + name + " " + atom(f.value(sel.X)) + " " + atom(f.valueAs(c.Args[0], sig.Params().At(0).Type())), sysStmt, true
	case "log.Logger.SetOutput":
		return "Std.loggerSetOutput " + atom(f.value(sel.X)) + " " + atom(f.asSink(c.Args[0], "Writer")), sysStmt, true
	case "time.Time.String":
		// UTC fixes the zone and strips the monotonic clock reading in Go.
		if utc, ok := ast.Unparen(sel.X).(*ast.CallExpr); ok {
			if fn := t.callee(utc); fn != nil && fn.Name() == "UTC" {
				if recv := fn.Type().(*types.Signature).Recv(); recv != nil {
					path, name, _ := sysNamed(recv.Type())
					if path == "time" && name == "Time" {
						return "Std.timeString " + atom(f.valueRecv(sel)), sysValue, true
					}
				}
			}
		}
		return t.unsupported(c, "time.Time.String requires t.UTC().String()"), sysValue, true
	case "time.Duration.Nanoseconds", "time.Duration.Microseconds", "time.Duration.Milliseconds",
		"time.Duration.Seconds", "time.Duration.Minutes", "time.Duration.Hours", "time.Duration.Abs",
		"time.Duration.Truncate", "time.Duration.String", "time.Duration.Round",
		"time.Month.String", "time.Weekday.String",
		"time.Time.Year", "time.Time.Month", "time.Time.Day", "time.Time.Hour", "time.Time.Minute", "time.Time.Second",
		"time.Time.Nanosecond", "time.Time.Weekday", "time.Time.YearDay", "time.Time.Date", "time.Time.Clock",
		"time.Time.AddDate", "time.Time.Truncate", "time.Time.Round", "time.Time.UTC", "time.Time.Local", "time.Time.In",
		"time.Time.Compare", "time.Time.Format",
		"time.Time.Sub", "time.Time.Add", "time.Time.Before", "time.Time.After", "time.Time.Equal",
		"time.Time.IsZero", "time.Time.Unix", "time.Time.UnixMilli", "time.Time.UnixMicro", "time.Time.UnixNano":
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		term := "Std." + strings.ToLower(rname) + name + " " + atom(f.valueRecv(sel))
		for i, a := range c.Args {
			term += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
		}
		return term, sysValue, true
	case "net/url.Values.Get", "net/url.Values.Has", "net/url.Values.Encode":
		// A read: the model of a nil map is the empty one (urlvalues.go).
		term := "Std.urlValues" + name + " " + atom(f.value(sel.X))
		for i, a := range c.Args {
			term += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
		}
		return term, sysValue, true
	case "net/url.URL.Redacted", "net/url.URL.String", "net/url.URL.Hostname", "net/url.URL.Port", "net/url.URL.EscapedPath", "net/url.URL.IsAbs", "net/url.URL.Query":
		if sl := t.info.Selections[sel]; sl != nil && len(sl.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		if name == "Redacted" {
			// A nil *URL returns "". Go takes the address of a URL value.
			recv := f.value(sel.X)
			if !t.isPointer(sel.X) {
				recv = "some " + atom(recv)
			}
			return "Std.urlRedacted " + atom(recv), sysValue, true
		}
		return "Std.url" + name + " " + atom(f.valueRecv(sel)), sysValue, true
	case "net/url.URL.ResolveReference", "net/url.URL.JoinPath":
		if sl := t.info.Selections[sel]; sl != nil && len(sl.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		// A nil receiver is a nil pointer: the model decides whether Go
		// panics. A URL value is addressable, so Go takes its address.
		recv := f.value(sel.X)
		if !t.isPointer(sel.X) {
			recv = "some " + atom(recv)
		}
		// The result is a new URL (JoinPath copies, ResolveReference builds
		// one), not a view of the receiver or the argument.
		return "Std.url" + name + " " + atom(recv) + f.callArgs(c, sig, nil), sysValue, true
	case "regexp.Regexp.ReplaceAllStringFunc":
		if sl := t.info.Selections[sel]; sl != nil && len(sl.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		// The callback runs in order on each match. It is a function of the
		// program that cannot write a captured variable or read an input
		// (closure.go, funcRef), so the model can call it as a GoM function.
		// The spec requires that it returns (does not panic).
		return "Std.regexpReplaceAllStringFunc " + atom(f.value(sel.X)) + " " +
			atom(f.valueAs(c.Args[0], sig.Params().At(0).Type())) + " " + atom(f.funcRaw(c.Args[1])), sysValue, true
	case "regexp.Regexp.Match", "regexp.Regexp.MatchString", "regexp.Regexp.FindString", "regexp.Regexp.FindIndex", "regexp.Regexp.FindStringIndex",
		"regexp.Regexp.FindStringSubmatch", "regexp.Regexp.FindSubmatchIndex", "regexp.Regexp.FindStringSubmatchIndex",
		"regexp.Regexp.FindAllString", "regexp.Regexp.FindAllStringSubmatch", "regexp.Regexp.Split",
		"regexp.Regexp.FindAllIndex", "regexp.Regexp.FindAllStringIndex",
		"regexp.Regexp.FindAllSubmatchIndex", "regexp.Regexp.FindAllStringSubmatchIndex",
		"regexp.Regexp.ReplaceAll", "regexp.Regexp.ReplaceAllString", "regexp.Regexp.ReplaceAllLiteral", "regexp.Regexp.ReplaceAllLiteralString", "regexp.Regexp.NumSubexp", "regexp.Regexp.String",
		"regexp.Regexp.SubexpNames", "regexp.Regexp.SubexpIndex",
		"regexp.Regexp.Find", "regexp.Regexp.FindAll", "regexp.Regexp.FindSubmatch", "regexp.Regexp.FindAllSubmatch":
		if sl := t.info.Selections[sel]; sl != nil && len(sl.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		// Keep the pointer: Split with a zero limit accepts a nil receiver.
		term := "Std.regexp" + name + " " + atom(f.value(sel.X))
		for i, a := range c.Args {
			term += " " + atom(f.valueAs(a, sig.Params().At(i).Type()))
		}
		return term, sysValue, true
	case "strings.Replacer.Replace":
		if _, isPtr := t.info.Types[sel.X].Type.Underlying().(*types.Pointer); !isPtr {
			return t.unsupported(c, "Replace on a strings.Replacer that is not a pointer (strings.NewReplacer gives a *strings.Replacer)"), sysValue, true
		}
		// The receiver is a pointer: the model panics if it is nil.
		return "Std.replacerReplace " + atom(f.value(sel.X)) + " " + atom(f.valueAs(c.Args[0], sig.Params().At(0).Type())), sysValue, true
	case "net/url.Userinfo.Username", "net/url.Userinfo.Password", "net/url.Userinfo.String":
		if sl := t.info.Selections[sel]; sl != nil && len(sl.Index()) > 1 {
			return t.unsupported(c, "a promoted "+name+" method"), sysValue, true
		}
		fn := name
		if name == "String" {
			fn = "UserinfoString"
		}
		// The receiver is a pointer: Username and Password accept nil.
		return "Std.url" + fn + " " + atom(f.value(sel.X)), sysValue, true
	case "sync.Mutex.Lock", "sync.Mutex.Unlock", "sync.RWMutex.Lock", "sync.RWMutex.Unlock", "sync.RWMutex.RLock", "sync.RWMutex.RUnlock":
		recv, ok := f.mutexRecv(sel)
		if !ok {
			return t.unsupported(c, "a promoted "+name+" method (an embedded mutex)"), sysStmt, true
		}
		if place, _ := t.lockHavoc(c); place != nil {
			// The struct that holds the mutex is new after the lock (issue
			// #147): an in-out call of the place (inoutArgs), in GoIO.
			fn := "Std.lockShared"
			if t.isPointer(place) {
				fn = "Std.lockSharedPtr"
			}
			return fn + " " + atom(recv) + " " + atom(f.value(place)), sysValue, true
		}
		f.lockGuard(c)
		return mutexFunc(rname, name) + " " + atom(recv), sysStmt, true
	}
	return "", 0, false
}

// valueRecv translates the receiver of a method with a value receiver: the
// value, or the value that a pointer points to.
func (f *funcCtx) valueRecv(sel *ast.SelectorExpr) string {
	x := f.value(sel.X)
	if _, isPtr := f.t.info.Types[sel.X].Type.Underlying().(*types.Pointer); isPtr {
		x = f.deref(x)
	}
	return x
}

// mutexFunc gives the Lean model of a method of a mutex.
func mutexFunc(typ, method string) string {
	if typ == "Mutex" {
		return "Std.mutex" + method
	}
	return "Std.rw" + method
}

// mutexRecv translates the receiver of a method of a mutex: the mutex, or a
// pointer to it. A promoted method (an embedded mutex) is not permitted.
func (f *funcCtx) mutexRecv(sel *ast.SelectorExpr) (string, bool) {
	if s := f.t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
		return "", false
	}
	x := f.value(sel.X)
	if _, isPtr := f.t.info.Types[sel.X].Type.Underlying().(*types.Pointer); isPtr {
		x = f.deref(x)
	}
	return x, true
}

// asFile translates the receiver of a method of *os.File.
func (f *funcCtx) asFile(e ast.Expr) string {
	return f.value(e)
}

// constArgs records an error for an argument from index i that is not a
// constant: the flags and the permissions of a file are not in the model, so
// only a constant is permitted (it cannot panic).
func (f *funcCtx) constArgs(c *ast.CallExpr, from ...int) {
	for _, i := range from {
		if i < len(c.Args) && f.t.info.Types[c.Args[i]].Value == nil {
			f.t.unsupported(c.Args[i], "an argument of "+f.t.callName(c)+" that is not a constant (the model does not have the flags and the permissions of a file)")
		}
	}
}

// envRead records an error for a read of the environment after a call of
// os.Setenv or os.Unsetenv in the same function: the model has no state for
// the environment, so it would give the old value.
func (f *funcCtx) envRead(c *ast.CallExpr) {
	if f.envSet {
		f.t.unsupported(c, f.t.callName(c)+" after os.Setenv or os.Unsetenv in the same function (the model has no state for the environment, so it would give the old value)")
	}
}

// loggerCall translates a method of *log.Logger that writes.
func (f *funcCtx) loggerCall(c *ast.CallExpr, sel *ast.SelectorExpr, name string) string {
	return f.outputTerm(c, "Std.logger"+name+"Result "+atom(f.value(sel.X)), name, c.Args)
}

// callName gives the name of the function that c calls, such as "fmt.Fprintf".
func (t *translator) callName(c *ast.CallExpr) string {
	if fn := t.callee(c); fn != nil && fn.Pkg() != nil {
		return fn.Pkg().Name() + "." + fn.Name()
	}
	return "this call"
}

// outputCall translates a call of fmt.Print, fmt.Fprint and the log
// functions: the writer, the format and the arguments.
func (f *funcCtx) outputCall(c *ast.CallExpr, path, name string) string {
	args := c.Args
	s := "Std." + path + name
	if strings.HasPrefix(name, "F") && path == "fmt" {
		s += " " + atom(f.asSink(args[0], "Writer"))
		args = args[1:]
	}
	return f.outputTerm(c, s, strings.TrimSuffix(name, "Result"), args)
}

// outputTerm adds the format and the arguments of a call that writes to s.
func (f *funcCtx) outputTerm(c *ast.CallExpr, s, name string, args []ast.Expr) string {
	if strings.HasSuffix(name, "f") {
		s += " " + atom(f.valueAs(args[0], types.Typ[types.String]))
		args = args[1:]
	}
	if c.Ellipsis.IsValid() {
		// fmt.Fprint(w, a...): the slice is one opaque argument; the text
		// is not in the model.
		last := args[len(args)-1]
		list := f.sysOutArgs(args[:len(args)-1])
		return s + " (" + list + " ++ [fmtOpaque " + atom(f.value(last)) + "])"
	}
	return s + " " + f.sysOutArgs(args)
}

// blankCall gives the call of `_, _ = f(…)` where f is a function that
// writes: the results are dropped.
func (f *funcCtx) blankCall(s *ast.AssignStmt) (*ast.CallExpr, bool) {
	if s.Tok != token.ASSIGN || len(s.Rhs) != 1 {
		return nil, false
	}
	for _, l := range s.Lhs {
		if id, ok := l.(*ast.Ident); !ok || id.Name != "_" {
			return nil, false
		}
	}
	call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if !ok {
		return nil, false
	}
	if _, kind, ok := f.sysCall(call); !ok || kind != sysStmt {
		return nil, false
	}
	return call, true
}

// flagSetMethod recognizes a method on the standard library type, including
// selections through a pointer. Callers check promotion separately.
func (t *translator) flagSetMethod(c *ast.CallExpr, name string) bool {
	fn := t.callee(c)
	if fn == nil || fn.Name() != name {
		return false
	}
	recv := fn.Type().(*types.Signature).Recv()
	if recv == nil {
		return false
	}
	path, typ, _ := sysNamed(recv.Type())
	return path == "flag" && typ == "FlagSet"
}

// The only exported field of FlagSet is a callback outside the snapshot.
func (t *translator) flagSetUsage(e *ast.SelectorExpr) bool {
	s := t.info.Selections[e]
	if s == nil || s.Kind() != types.FieldVal || e.Sel.Name != "Usage" {
		return false
	}
	obj := s.Obj()
	_, callback := obj.Type().Underlying().(*types.Signature)
	return callback && obj.Pkg() != nil && obj.Pkg().Path() == "flag"
}
