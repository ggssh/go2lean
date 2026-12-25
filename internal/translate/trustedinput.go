package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// The inputs that a //lean:trusted body reads (issue #897). A trusted function
// is an opaque constant in the model. In GoM that is one value for each value of
// the arguments, so a proof can equate two calls. So a trusted function runs in
// GoIO (inputs.go), unless each thing that its body uses gives the same result
// for the same arguments: the functions of the library in sameStd, the ones that
// go2lean has a model for in GoM, and the code of the program, which stateUses
// follows.

// sameStd are the packages of the standard library whose functions and
// variables give the same result for the same arguments, but not the ones
// after them.
var sameStd = map[string][]string{
	"bufio": nil, "bytes": nil, "cmp": nil, "compress/bzip2": nil, "compress/flate": nil, "compress/gzip": nil, "compress/lzw": nil,
	"compress/zlib": nil, "container/heap": nil, "container/list": nil, "container/ring": nil,
	"context":    {"Cause", "AfterFunc", "Context.Err", "Context.Done", "Context.Deadline"},
	"crypto/aes": nil, "crypto/cipher": nil, "crypto/des": nil, "crypto/ed25519": {"GenerateKey"}, "crypto/hmac": nil,
	"crypto/md5": nil, "crypto/rc4": nil, "crypto/sha1": nil, "crypto/sha256": nil, "crypto/sha512": nil, "crypto/subtle": nil, "embed": nil,
	"encoding": nil, "encoding/ascii85": nil, "encoding/asn1": nil, "encoding/base32": nil, "encoding/base64": nil, "encoding/binary": nil,
	"encoding/csv": nil, "encoding/hex": nil, "encoding/json": nil, "encoding/pem": nil, "encoding/xml": nil, "errors": nil, "fmt": nil,
	"go/ast": nil, "go/constant": nil, "go/format": nil, "go/scanner": nil, "go/token": nil, "hash": nil, "hash/adler32": nil,
	"hash/crc32": nil, "hash/crc64": nil, "hash/fnv": nil, "html": nil, "html/template": {"ParseFiles", "ParseGlob", "ParseFS", "Template.ParseFiles", "Template.ParseGlob", "Template.ParseFS"},
	"io": {"Reader.Read", "ReaderAt.ReadAt", "ByteReader.ReadByte", "RuneReader.ReadRune", "Pipe"}, "iter": {"Pull", "Pull2"},
	"maps": {"All", "Keys", "Values"}, "math": nil, "math/big": {"Int.Rand"}, "math/bits": nil, "math/cmplx": nil,
	"net/netip": nil, "net/textproto": nil, "net/url": nil, "path": nil,
	"reflect": {"Select", "Value.MapKeys", "Value.MapRange", "Value.Seq", "Value.Seq2", "Value.Pointer", "Value.UnsafePointer", "Value.UnsafeAddr", "Value.InterfaceData", "Value.Recv", "Value.TryRecv", "Value.TrySend"},
	"regexp":  nil, "regexp/syntax": nil, "slices": nil, "sort": nil, "strconv": nil, "strings": nil,
	"sync": {"Pool.Get", "Pool.Put", "Mutex.TryLock", "RWMutex.TryLock", "RWMutex.TryRLock", "WaitGroup.Go",
		"Map.Load", "Map.LoadOrStore", "Map.LoadAndDelete", "Map.Swap", "Map.CompareAndSwap", "Map.CompareAndDelete", "Map.Range"},
	"text/scanner": nil, "text/tabwriter": nil, "text/template": {"ParseFiles", "ParseGlob", "ParseFS", "Template.ParseFiles", "Template.ParseGlob", "Template.ParseFS"},
	"text/template/parse": nil, "unicode": nil, "unicode/utf16": nil, "unicode/utf8": nil,
}

// sameStdFuncs are functions like the ones of sameStd in other packages. The
// environment has one value for the run (docs/trust.md).
var sameStdFuncs = map[string][]string{
	"os":            {"Getenv", "LookupEnv", "Environ", "Expand", "ExpandEnv", "Exit", "IsNotExist", "IsExist", "IsPermission"},
	"path/filepath": {"Base", "Clean", "Dir", "Ext", "FromSlash", "IsAbs", "IsLocal", "Join", "Match", "Rel", "Split", "SplitList", "ToSlash", "VolumeName"},
	"runtime":       {"GC", "Gosched", "KeepAlive"},
	"time":          {"Date", "FixedZone", "Parse", "ParseDuration", "ParseInLocation", "Sleep", "Unix", "UnixMicro", "UnixMilli"},
	"log":           {"SetFlags", "SetPrefix", "SetOutput"},
	"unsafe":        nil,
}

// readsUnseen tells if n, a node of a body, reads an input: something that can
// give another result the next time with the same arguments.
func (b *bodyFlow) readsUnseen(n ast.Node) bool {
	t := b.t
	if b.showsHidden(n) {
		return true
	}
	switch n := n.(type) {
	case *ast.SelectStmt, *ast.GoStmt:
		return true // the order of the goroutines
	case *ast.RangeStmt:
		if _, ok := t.typeOf(n.X).Underlying().(*types.Map); ok {
			return !b.anyOrder(n)
		}
	case *ast.CallExpr:
		if t.inputCall(n) {
			return true
		}
		if tv := t.info.Types[n.Fun]; tv.IsType() {
			return isUintptr(tv.Type) && !isUintptr(t.typeOf(n.Args[0])) && isUnsafePointer(t.typeOf(n.Args[0])) // an address
		}
		if fn := t.callee(n); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "fmt" {
			return b.printsAddress(n)
		}
	case *ast.Ident:
		switch o := t.info.Uses[n].(type) {
		case *types.Var:
			if o.IsField() || o.Pkg() == nil || !isGlobalVar(o) {
				return false
			}
			if o.Pkg() == t.pkg || t.isDep(o.Pkg()) {
				return isStateful(t, o.Type())
			}
			if isError(o.Type()) {
				return false
			}
			_, ok := sameStd[o.Pkg().Path()]
			return !ok && !(o.Pkg().Path() == "os" && slices.Contains([]string{"Args", "Stdout", "Stderr"}, o.Name())) &&
				!(o.Pkg().Path() == "time" && slices.Contains([]string{"UTC", "Local"}, o.Name()))
		case *types.Func:
			fn := o.Origin()
			if fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
				return false // stateUses follows it
			}
			if c := b.callOf(n); c != nil && !t.otherModule(fn.Pkg()) && t.modelsCall(c) {
				return false // inputCall has the inputs of the models
			}
			return !t.isSameStd(fn) && !b.sortedKeys(n)
		}
	}
	return false
}

// showsEmpty are the functions of the standard library, except reflect and fmt,
// that can give another result for a nil slice than for an empty one that is
// not nil.
var showsEmpty = map[string][]string{
	"encoding/asn1": {"Marshal", "MarshalWithParams"},
	"encoding/json": {"Marshal", "MarshalIndent", "Encoder.Encode", "RawMessage.MarshalJSON"},
	"encoding/xml":  {"Marshal", "MarshalIndent", "Encoder.Encode", "Encoder.EncodeElement"},
	"go/ast":        {"Fprint", "Print"},
	"html/template": {"Template.Execute", "Template.ExecuteTemplate"},
	"text/template": {"Template.Execute", "Template.ExecuteTemplate"},
}

// showsHidden tells if n reads something of a slice that the model does not
// have (issue #988): the capacity, or whether an empty slice is nil. Two
// arguments that are equal in the model can differ in it, so a function that
// reads it can give two results for them, as for an input.
func (b *bodyFlow) showsHidden(n ast.Node) bool {
	t := b.t
	switch n := n.(type) {
	case *ast.BinaryExpr:
		s := n.X
		if isNil(t.info, s) {
			s = n.Y
		} else if !isNil(t.info, n.Y) {
			return false
		}
		return isSliceType(t.typeOf(s)) && !t.nilFactOf(s)
	case *ast.SwitchStmt:
		// switch s { case nil: } compares s with nil.
		return n.Tag != nil && isSliceType(t.typeOf(n.Tag)) && !t.nilFactOf(n.Tag)
	case *ast.CallExpr:
		if isBuiltinCall(t.info, n, "cap") {
			return isSliceType(t.typeOf(n.Args[0]))
		}
		if t.pointerOfEmpty(n) {
			return !t.nilFactOf(n.Args[0]) && !b.keepsPointer(n)
		}
		if t.isUnsafeCall(n, "StringData") {
			// The pointer of an empty string is nil or not, as the one of the slice
			// that the string is from.
			return !b.keepsPointer(n)
		}
		fn, args := t.calledWith(n)
		if fn == nil || !canShowEmpty(fn) {
			return false
		}
		if fn.Pkg().Path() == "fmt" {
			// The format is the parameter before the last one.
			if i := fn.Type().(*types.Signature).Params().Len() - 2; i >= len(n.Args) || !sharpFormat(t.info.Types[n.Args[i]]) {
				return false
			}
		}
		return slices.ContainsFunc(args, t.hidesNil) && !b.showsNothing(n, fn)
	case *ast.Ident:
		// The function as a value: go2lean does not follow the calls of it.
		fn, ok := t.info.Uses[n].(*types.Func)
		return ok && canShowEmpty(fn) && b.callOf(n) == nil
	}
	return false
}

// calledWith gives the function or the method that c calls, and the values that it can
// show: the arguments, and for MarshalJSON the receiver. It also follows a method expression:
// (*json.Encoder).Encode(e, s).
func (t *translator) calledWith(c *ast.CallExpr) (*types.Func, []ast.Expr) {
	if fn := t.callee(c); fn != nil {
		if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && fn.Name() == "MarshalJSON" {
			return fn, append([]ast.Expr{sel.X}, c.Args...)
		}
		return fn, c.Args
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodExpr {
			fn := s.Obj().(*types.Func)
			if fn.Name() != "MarshalJSON" && len(c.Args) > 0 {
				return fn, c.Args[1:]
			}
			return fn, c.Args
		}
	}
	return nil, nil
}

// quietValue are the methods of reflect.Value that give or write the same for a
// nil slice and for an empty one that is not nil. IsNil, IsZero, Cap, Interface,
// Slice and the others can show it.
var quietValue = []string{"Bool", "CanAddr", "CanInterface", "CanSet", "Elem", "Field", "Float", "Index", "Int", "IsValid", "Kind", "Len",
	"NumField", "SetBool", "SetFloat", "SetInt", "SetString", "SetUint", "String", "Type", "Uint"}

// showsNothing tells if the call c of fn, a function of canShowEmpty, shows
// nothing of its arguments to the body: a Marshal whose results nothing uses
// (stateUses follows the methods that it calls), or a reflect.ValueOf on which
// the body calls only methods of quietValue, in one expression.
func (b *bodyFlow) showsNothing(c *ast.CallExpr, fn *types.Func) bool {
	_, dropped := b.parent[c].(*ast.ExprStmt)
	switch fn.FullName() {
	case "encoding/json.Marshal", "encoding/json.MarshalIndent", "encoding/xml.Marshal", "encoding/xml.MarshalIndent", "encoding/asn1.Marshal":
		return dropped
	case "reflect.ValueOf":
	default:
		return false
	}
	for !dropped {
		sel, ok := b.parent[c].(*ast.SelectorExpr)
		if !ok || !slices.Contains(quietValue, sel.Sel.Name) {
			return false
		}
		if c, ok = b.parent[sel].(*ast.CallExpr); !ok || c.Fun != sel {
			return false // a method value
		}
		if types.TypeString(b.t.typeOf(c), nil) != "reflect.Value" {
			return true
		}
		_, dropped = b.parent[c].(*ast.ExprStmt)
	}
	return true
}

// pointerOfEmpty tells if c gives a pointer for a slice that is nil only for a nil
// slice: unsafe.SliceData(s), or a conversion of s to a pointer to an array of no
// elements.
func (t *translator) pointerOfEmpty(c *ast.CallExpr) bool {
	if len(c.Args) != 1 || !isSliceType(t.typeOf(c.Args[0])) {
		return false
	}
	if tv := t.info.Types[c.Fun]; tv.IsType() {
		p, ok := tv.Type.Underlying().(*types.Pointer)
		return ok && isArrayOf(p.Elem(), 0)
	}
	return t.isUnsafeCall(c, "SliceData")
}

func isArrayOf(ty types.Type, n int64) bool {
	a, ok := ty.Underlying().(*types.Array)
	return ok && a.Len() == n
}

// isUnsafeCall tells if c calls the function name of the package unsafe.
func (t *translator) isUnsafeCall(c *ast.CallExpr, name string) bool {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	b, ok := t.info.Uses[sel.Sel].(*types.Builtin)
	return ok && b.Name() == name
}

// keepsPointer tells if the pointer that c gives is only the first argument of
// unsafe.String or unsafe.Slice, with the length of the same value: what the body
// does with the string or the slice shows the pointer only in a comparison of the
// slice with nil, unsafe.SliceData or unsafe.StringData, and showsHidden asks about
// each. With another length, the call panics for nil and not for an empty slice that
// has a capacity.
// The value is a variable or a field of one: only then is an equal text an equal value
// (the text of each composite literal is {…}).
func (b *bodyFlow) keepsPointer(c *ast.CallExpr) bool {
	p, ok := b.parent[c].(*ast.CallExpr)
	if !ok || !b.t.isUnsafeCall(p, "String") && !b.t.isUnsafeCall(p, "Slice") {
		return false
	}
	n, ok := ast.Unparen(p.Args[1]).(*ast.CallExpr)
	return ok && isBuiltinCall(b.t.info, n, "len") && isFieldPath(ast.Unparen(c.Args[0])) &&
		types.ExprString(ast.Unparen(n.Args[0])) == types.ExprString(ast.Unparen(c.Args[0]))
}

// showsEmptyMethod tells if a type of the library in showsEmpty has a method of
// this name there.
func showsEmptyMethod(name string) bool {
	for _, keys := range showsEmpty {
		for _, key := range keys {
			if _, m, ok := strings.Cut(key, "."); ok && m == name {
				return true
			}
		}
	}
	return false
}

// canShowEmpty tells if fn is a function of the standard library that can show
// which empty slice an argument is, or a method of an interface that can have a
// value of the library with such a method.
func canShowEmpty(fn *types.Func) bool {
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil && types.IsInterface(recv.Type()) {
		return showsEmptyMethod(fn.Name())
	}
	if fn.Pkg() == nil {
		return false
	}
	switch path, key := fn.Pkg().Path(), funcKey(fn); path {
	case "fmt":
		return slices.Contains([]string{"Appendf", "Errorf", "Fprintf", "Printf", "Sprintf"}, key) // %#v
	case "reflect":
		return key != "TypeOf" && fn.Type().(*types.Signature).Params().Len() > 0
	default:
		return slices.Contains(showsEmpty[path], key)
	}
}

// nilFactOf tells if the program shows which empty slice an empty s is.
func (t *translator) nilFactOf(s ast.Expr) bool {
	return t.nilExprHas(s, nilIfEmpty) || t.nilExprHas(s, notNil)
}

// hidesNil tells if the value e can have an empty slice in it, for which the
// program does not show if it is nil.
func (t *translator) hidesNil(e ast.Expr) bool {
	ty := t.typeOf(e)
	if s, ok := ty.Underlying().(*types.Slice); ok && t.nilFactOf(e) {
		ty = s.Elem()
	}
	return t.holdsAny(ty) || holdsSlice(ty)
}

func holdsSlice(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isSliceType(ty) })
	return found
}

// sharpFormat tells if the format can have the verb %#v.
func sharpFormat(tv types.TypeAndValue) bool {
	return tv.Value == nil || strings.Contains(tv.Value.ExactString(), "#")
}

func isUnsafePointer(ty types.Type) bool {
	b, ok := ty.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

// isSameStd tells if the function fn is one of the standard library that gives
// the same result for the same arguments.
func (t *translator) isSameStd(fn *types.Func) bool {
	path, key := fn.Pkg().Path(), funcKey(fn)
	if t.otherModule(fn.Pkg()) {
		return false
	}
	if not, ok := sameStd[path]; ok {
		return !slices.Contains(not, key)
	}
	if path == "time" && fn.Type().(*types.Signature).Recv() != nil {
		recv, _, _ := strings.Cut(key, ".")
		return slices.Contains([]string{"Duration", "Location", "Month", "Time", "Weekday"}, recv)
	}
	return slices.Contains(sameStdFuncs[path], key)
}

// callOf gives the call whose function the identifier id names, or nil.
func (b *bodyFlow) callOf(id *ast.Ident) *ast.CallExpr {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.SelectorExpr:
			if p.Sel != e {
				return nil
			}
			e = p
		case *ast.ParenExpr:
			e = p
		case *ast.IndexExpr, *ast.IndexListExpr:
			e = p.(ast.Expr)
		case *ast.CallExpr:
			if p.Fun == e {
				return p
			}
			return nil
		default:
			return nil
		}
	}
}

// sortedKeys tells if id is the function of maps.Keys(m) or maps.Values(m) in
// a call of slices.Sorted.
func (b *bodyFlow) sortedKeys(id *ast.Ident) bool {
	c := b.callOf(id)
	if c == nil {
		return false
	}
	up, ok := b.parent[c].(*ast.CallExpr)
	if !ok || up.Fun == c {
		return false
	}
	fn := b.t.callee(up)
	s, ok := b.t.typeOf(up).Underlying().(*types.Slice)
	return fn != nil && fn.FullName() == "slices.Sorted" && ok && !isFloat(s.Elem())
}

// anyOrder tells if the loop n over a map gives the same for each order of
// the entries: it only adds integers, writes an element for the key, or
// appends to a slice that the next statement sorts.
func (b *bodyFlow) anyOrder(n *ast.RangeStmt) bool {
	t := b.t
	key, _ := n.Key.(*ast.Ident)
	fine, memory := true, false
	ops := map[types.Object]token.Token{}
	// adds records x op= …: with two operators the order can change x.
	adds := func(x ast.Expr, op token.Token) {
		if !isIdent(x) || !isInteger(t.typeOf(x)) {
			fine = false
			return
		}
		o := t.info.ObjectOf(ast.Unparen(x).(*ast.Ident))
		if was, ok := ops[o]; ok && was != op {
			fine = false
		}
		ops[o] = op
	}
	var stmt func(s ast.Stmt)
	stmt = func(s ast.Stmt) {
		switch s := s.(type) {
		case nil, *ast.EmptyStmt:
		case *ast.BlockStmt:
			for _, s := range s.List {
				stmt(s)
			}
		case *ast.IfStmt:
			fine = fine && s.Init == nil && !hasCall(t.info, s.Cond) && !b.readsOuterWrites(s.Cond, n)
			stmt(s.Body)
			if s.Else != nil {
				stmt(s.Else)
			}
		case *ast.BranchStmt:
			fine = fine && s.Tok == token.CONTINUE && s.Label == nil
		case *ast.IncDecStmt:
			adds(s.X, token.ADD_ASSIGN)
		case *ast.AssignStmt:
			if len(s.Lhs) != 1 || hasCallOtherThanAppend(t.info, s.Rhs[0]) || b.readsOuterWrites(s.Rhs[0], n) {
				fine = false
				return
			}
			switch s.Tok {
			case token.ADD_ASSIGN, token.OR_ASSIGN, token.AND_ASSIGN, token.XOR_ASSIGN:
				adds(s.Lhs[0], s.Tok)
			case token.ASSIGN:
				memory = true
				switch l := s.Lhs[0].(type) {
				case *ast.IndexExpr:
					_, isMap := t.typeOf(l.X).Underlying().(*types.Map)
					id, _ := l.Index.(*ast.Ident)
					fine = fine && isMap && isIdent(l.X) && id != nil && key != nil && t.info.Uses[id] == t.info.Defs[key] && t.info.Defs[key] != nil &&
						!slices.ContainsFunc(b.uses[t.info.ObjectOf(id).(*types.Var)], b.isTarget)
				case *ast.Ident:
					c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
					fine = fine && ok && isBuiltinCall(t.info, c, "append") && types.ExprString(c.Args[0]) == l.Name && b.sortsNext(n, t.info.Uses[l])
				default:
					fine = false
				}
			default:
				fine = false
			}
		default:
			fine = false
		}
	}
	stmt(n.Body)
	return fine && !b.readsAlias(n, memory)
}

// readsAlias tells if the loop n over a map can read, with another name, what
// it writes: a variable through a pointer, or with memory (the loop writes
// elements) an element or the length of a slice or a map.
func (b *bodyFlow) readsAlias(n *ast.RangeStmt, memory bool) (reads bool) {
	t := b.t
	ast.Inspect(n.Body, func(x ast.Node) bool {
		switch x := x.(type) {
		case *ast.StarExpr:
			reads = true
		case *ast.SelectorExpr:
			s := t.info.Selections[x]
			reads = reads || s != nil && s.Indirect()
		case *ast.IndexExpr:
			reads = reads || memory && !b.isTargetExpr(x)
		case *ast.CallExpr:
			reads = reads || memory && isBuiltinCall(t.info, x, "len") && !isString(t.typeOf(x.Args[0]))
		}
		return true
	})
	return reads
}

// isTargetExpr tells if the code gives the place e a value.
func (b *bodyFlow) isTargetExpr(e ast.Expr) bool {
	as, ok := b.parent[e].(*ast.AssignStmt)
	return ok && slices.Contains(as.Lhs, e)
}

// readsOuterWrites tells if e reads a variable that the loop n writes, other
// than the first argument of an append.
func (b *bodyFlow) readsOuterWrites(e ast.Expr, n *ast.RangeStmt) (reads bool) {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(b.t.info, c, "append") {
		for _, a := range c.Args[1:] {
			reads = reads || b.readsOuterWrites(a, n)
		}
		return reads
	}
	ast.Inspect(e, func(x ast.Node) bool {
		if id, ok := x.(*ast.Ident); ok {
			if v, ok := b.t.info.Uses[id].(*types.Var); ok {
				for _, u := range b.uses[v] {
					reads = reads || n.Body.Pos() <= u.Pos() && u.Pos() < n.Body.End() && b.isTarget(u)
				}
			}
		}
		return true
	})
	return reads
}

func hasCallOtherThanAppend(info *types.Info, e ast.Expr) bool {
	if c, ok := ast.Unparen(e).(*ast.CallExpr); ok && isBuiltinCall(info, c, "append") {
		return slices.ContainsFunc(c.Args, func(a ast.Expr) bool { return hasCall(info, a) })
	}
	return hasCall(info, e)
}

// sortsNext tells if the statement after the loop n sorts the variable o of
// strings or numbers, so that its elements are in one order.
func (b *bodyFlow) sortsNext(n *ast.RangeStmt, o types.Object) bool {
	es, ok := b.next(n).(*ast.ExprStmt)
	if !ok {
		return false
	}
	c, ok := es.X.(*ast.CallExpr)
	if !ok || len(c.Args) != 1 || !isIdent(c.Args[0]) || b.t.info.Uses[c.Args[0].(*ast.Ident)] != o {
		return false
	}
	fn := b.t.callee(c)
	if s, ok := o.Type().Underlying().(*types.Slice); !ok || isFloat(s.Elem()) {
		return false // 0 and -0 are equal
	}
	return fn != nil && slices.Contains([]string{"sort.Strings", "sort.Ints", "slices.Sort"}, fn.FullName())
}

// printsAddress tells if the call c of a function of fmt can print an address:
// with the verb %p, or a pointer, a channel or a function inside a value.
func (b *bodyFlow) printsAddress(c *ast.CallExpr) bool {
	t := b.t
	for _, a := range c.Args {
		tv := t.info.Types[a]
		if tv.Value != nil {
			if strings.Contains(tv.Value.ExactString(), "%") && strings.Contains(tv.Value.ExactString(), "p") && verbP(tv.Value.ExactString()) {
				return true
			}
			continue
		}
		if tv.Type == nil || isError(tv.Type) {
			continue
		}
		if t.holdsAny(tv.Type) {
			if !b.fromCaller(a) {
				return true // it can have a pointer
			}
			continue
		}
		if t.hasTextMethod(tv.Type) {
			continue // it prints itself
		}
		ty := tv.Type
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem() // fmt prints &{…}
			switch ty.Underlying().(type) {
			case *types.Struct, *types.Array, *types.Slice, *types.Map:
			default:
				return true
			}
		}
		found := false
		typesIn(ty, func(ty types.Type) {
			switch u := ty.Underlying().(type) {
			case *types.Pointer:
				found = found || !t.hasTextMethod(ty) && !neverWritten(ty)
			case *types.Chan, *types.Signature:
				found = true
			case *types.Basic:
				found = found || u.Kind() == types.UnsafePointer
			}
		})
		if found {
			return true
		}
	}
	return false
}

// fromCaller tells if e is a parameter or a part of one: a pointer in it is one
// that the caller has.
func (b *bodyFlow) fromCaller(e ast.Expr) bool {
	v, _ := b.t.rootObj(e).(*types.Var)
	return b.inParam(e) && !slices.ContainsFunc(b.uses[v], b.isTarget)
}

// inParam tells if e is a parameter or a part of one, and the body gives the
// parameter itself no other value.
func (b *bodyFlow) inParam(e ast.Expr) bool {
	v, ok := b.t.rootObj(e).(*types.Var)
	return ok && slices.Contains(allParams(b.t.funcObj(b.fd).Type().(*types.Signature)), v) && !slices.ContainsFunc(b.uses[v], b.assigned)
}

// verbP tells if a format has the verb %p, also with flags.
func verbP(s string) bool {
	for i := 0; i < len(s); i++ {
		if s[i] != '%' {
			continue
		}
		for i++; i < len(s) && strings.IndexByte("+-# 0123456789.*[]", s[i]) >= 0; i++ {
		}
		if i < len(s) && s[i] == 'p' {
			return true
		}
	}
	return false
}

// holdsAny tells if a value of type ty has an interface that is not an error.
func (t *translator) holdsAny(ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) { found = found || isTypeParam(ty) || types.IsInterface(ty) && !isError(ty) })
	return found
}

// isStateful tells if a value of type ty can have an interface of the
// standard library, or a pointer to a type of another module or of the
// library, whose methods can give another result at each call: an io.Reader,
// a *sql.DB. The model of such a value does not change.
func isStateful(t *translator, ty types.Type) (found bool) {
	typesIn(ty, func(ty types.Type) {
		if neverWritten(ty) || isContext(ty) || isError(ty) {
			return
		}
		elem := ty
		p, isPtr := ty.Underlying().(*types.Pointer)
		if isPtr {
			elem = types.Unalias(p.Elem())
		}
		n, ok := elem.(*types.Named)
		if !ok || n.Obj().Pkg() == nil || n.Obj().Pkg() == t.pkg || t.isDep(n.Obj().Pkg()) {
			return
		}
		path := n.Obj().Pkg().Path()
		_, pure := sameStd[path]
		switch {
		case types.IsInterface(elem):
			found = found || !slices.Contains([]string{"fmt", "sort", "hash", "reflect", "container/heap", "cmp", "encoding", "encoding/json"}, path)
		case isPtr:
			found = found || !pure && path != "time"
		}
	})
	return found
}

// unseenInputs gives the trusted functions that read an input that findInputs
// does not see. A function that gives nothing back and does not change the
// state is not one: there is no value to equate.
func (t *translator) unseenInputs(funcs []*ast.FuncDecl) map[*types.Func]bool {
	out := map[*types.Func]bool{}
	for _, fd := range funcs {
		u := t.trustedState(fd)
		if u == nil {
			continue
		}
		fn := t.funcObj(fd)
		if fn.Type().(*types.Signature).Results().Len() == 0 && len(t.inout[fn]) == 0 && !u.writes() {
			continue
		}
		input := u.input
		b := t.newBodyFlow(fd)
		for _, p := range allParams(fn.Type().(*types.Signature)) {
			input = input || len(b.uses[p]) > 0 && isStateful(t, p.Type())
		}
		if input {
			out[fn] = true
		}
	}
	return out
}
