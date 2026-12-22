package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// The types with state: strings.Builder and bytes.Buffer
// (lean/Go2Lean/State.lean).
//
// A method that writes the receiver gives the new receiver after its
// results, as a function that writes a slice parameter does, and the caller
// takes it back (callWithWriteBack). So these calls are in-out calls: see
// inoutArgs. fmt.Fprint, Fprintln and Fprintf write the buffer too, with the
// text of fmt.Sprintf (the model does not know it).

// stateOp is a call of a method of strings.Builder or bytes.Buffer, or of
// fmt.Fprint* with one of them as the writer.
type stateOp struct {
	typ    string   // "Builder", "Buffer", "StrReader", "Atomic", "SyncMap", "Once", "Flag" or "Reader"
	method string   // the method, or "Fprint", "Fprintln" or "Fprintf"
	fn     bool     // a function of sync/atomic, such as atomic.AddInt64(&x, d): args[0] is not in args
	lead   ast.Expr // an argument of the model that comes before recv and that the call does not write: the reader of r.Read(p)
	recv   ast.Expr // the receiver: a value, or a pointer if ptr
	also   ast.Expr // a second value that the call writes: the p of b.Read(p)
	ptr    bool     // recv has a pointer type
	write  bool     // the call writes the buffer
	bytes  bool     // typ is StrReader and the receiver is a bytes.Reader (its errors and ReadAt differ)
	args   []ast.Expr
	extra  []ast.Expr // more values that the call writes: the destinations of a flag.FlagSet.Parse
	reg    *flagReg   // typ is FlagSet: a registration
	parse  *flagParse // typ is FlagSet: Parse
}

// stateNamed tells if ty is strings.Builder or bytes.Buffer, or a pointer
// to one of them.
func stateNamed(ty types.Type) (typ string, ptr bool, ok bool) {
	path, name, ptr := sysNamed(ty)
	switch path + "." + name {
	case "strings.Builder":
		return "Builder", ptr, true
	case "bytes.Buffer":
		return "Buffer", ptr, true
	case "strings.Reader", "bytes.Reader":
		return "StrReader", ptr, true
	case "sync/atomic.Int64", "sync/atomic.Int32", "sync/atomic.Uint64", "sync/atomic.Uint32", "sync/atomic.Bool":
		return "Atomic", ptr, true
	case "sync.Map":
		return "SyncMap", ptr, true
	case "sync.Once":
		return "Once", ptr, true
	}
	return "", false, false
}

// isSyncMap tells if a type is sync.Map.
func isSyncMap(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "sync" && name == "Map" && !ptr
}

// syncZero gives the zero value of sync.Map and of the types of sync/atomic.
func syncZero(ty types.Type) (string, bool) {
	if path, name, ptr := sysNamed(ty); path == "bytes" && name == "Reader" && !ptr {
		// The zero bytes.Reader is a reader of no bytes that words its errors as bytes.Reader.
		return "({ isBytes := true } : Go2Lean.StrReader)", true
	}
	if isSyncMap(ty) || isRegexpType(ty) {
		return "default", true
	}
	if path, name, ptr := sysNamed(ty); path == "sync/atomic" && !ptr {
		if name == "Bool" {
			return "false", true
		}
		if _, ok := sysType(ty); ok {
			return "0", true
		}
	}
	return "", false
}

// atomicFuncs are the functions of sync/atomic that the models have: the
// operation, then the type that is in the name.
var atomicFuncs = map[string]bool{"Add": true, "Load": true, "Store": true, "Swap": true, "CompareAndSwap": true}

// atomicFuncOp splits the name of a function of sync/atomic, such as
// "AddInt64", into the operation and the type.
func atomicFuncOp(name string) (op string, ok bool) {
	for _, ty := range []string{"Int32", "Int64", "Uint32", "Uint64"} {
		if o, found := strings.CutSuffix(name, ty); found && atomicFuncs[o] {
			return o, true
		}
	}
	return "", false
}

// stateWriteMethods and stateReadMethods are the methods that the models have.
var stateWriteMethods = map[string]map[string]bool{
	"Builder": {"WriteString": true, "WriteByte": true, "WriteRune": true, "Write": true, "Reset": true, "Grow": true},
	"Buffer": {"WriteString": true, "WriteByte": true, "WriteRune": true, "Write": true, "Reset": true, "Grow": true,
		"Read": true, "ReadByte": true, "ReadRune": true, "ReadBytes": true, "ReadString": true, "Next": true, "Truncate": true, "WriteTo": true,
		"UnreadByte": true, "UnreadRune": true},
	"StrReader": {"Read": true, "ReadByte": true, "ReadRune": true, "UnreadByte": true, "UnreadRune": true, "Seek": true,
		"ReadAt": true, "WriteTo": true, "Reset": true},
	"Atomic":  {"Store": true, "Add": true, "Swap": true, "CompareAndSwap": true},
	"SyncMap": {"Store": true, "LoadOrStore": true, "LoadAndDelete": true, "Delete": true},
	"Once":    {"Do": true},
}

// bufferReads are the methods of bytes.Buffer that take bytes from the front: they change
// no byte of the memory, so the bytes that b.Bytes() or b.Next(n) show stay.
var bufferReads = map[string]bool{"Read": true, "ReadByte": true, "ReadRune": true, "ReadBytes": true, "ReadString": true,
	"Next": true, "WriteTo": true, "ReadAll": true, "UnreadByte": true, "UnreadRune": true}

var stateReadMethods = map[string]map[string]bool{
	"Builder":   {"String": true, "Len": true},
	"Buffer":    {"String": true, "Len": true, "Bytes": true},
	"StrReader": {"Len": true, "Size": true},
	"Atomic":    {"Load": true},
	"SyncMap":   {"Load": true},
}

// stateOpOf gives the operation of a call of a method of strings.Builder or
// bytes.Buffer that the models have, or of fmt.Fprint* on one of them.
func (t *translator) stateOpOf(c *ast.CallExpr) *stateOp {
	if op := t.json.unmarshal[c]; op != nil {
		return op // json.Unmarshal(data, &s): the model gives the error and the new s (json.go)
	}
	if op := t.csv.writes[c]; op != nil {
		return op // w.Write(vals) of a csv.Writer: the records go to its buffer (csv.go)
	}
	if fn := t.callee(c); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "sync/atomic" && fn.Type().(*types.Signature).Recv() == nil {
		// atomic.AddInt64(&x, d): the operand of & is the value that changes.
		op, ok := atomicFuncOp(fn.Name())
		if !ok || len(c.Args) == 0 {
			return nil
		}
		u, isAddr := ast.Unparen(c.Args[0]).(*ast.UnaryExpr)
		if !isAddr || u.Op != token.AND {
			return nil
		}
		return &stateOp{typ: "Atomic", method: op, recv: u.X, write: stateWriteMethods["Atomic"][op], fn: true, args: c.Args[1:]}
	}
	if fn := t.callee(c); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "flag" && fn.Type().(*types.Signature).Recv() == nil {
		// flag.StringVar(&x, name, value, usage): the operand of & is the value that changes.
		switch fn.Name() {
		case "StringVar", "IntVar", "BoolVar", "DurationVar":
			if len(c.Args) != 4 {
				return nil
			}
			u, isAddr := ast.Unparen(c.Args[0]).(*ast.UnaryExpr)
			if !isAddr || u.Op != token.AND {
				return nil
			}
			return &stateOp{typ: "Flag", method: fn.Name(), recv: u.X, write: true, fn: true, args: c.Args[1:]}
		}
		return nil
	}
	if op := t.flagMutOp(c); op != nil {
		return op
	}
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && len(c.Args) == 1 {
		// r.Read(p): the model gives the count, the error and the new p.
		if s := t.info.Selections[sel]; s != nil && s.Kind() == types.MethodVal && len(s.Index()) == 1 && sel.Sel.Name == "Read" {
			if path, name, ptr := sysNamed(t.info.Types[sel.X].Type); (path == "io" && name == "Reader" && !ptr) || (path == "os" && name == "File" && ptr) {
				return &stateOp{typ: "Reader", method: "Read", lead: sel.X, recv: c.Args[0], write: true, fn: true}
			}
		}
	}
	if isPkgFunc(t.info, c, "io", "ReadFull") && len(c.Args) == 2 {
		// io.ReadFull(r, p): the model gives the count, the error and the new p,
		// as r.Read(p) does. The bytes of p past the count are not known: the
		// Reader contract lets a Read use all of p as scratch (issue #378).
		return &stateOp{typ: "Reader", method: "ReadFull", lead: c.Args[0], recv: c.Args[1], write: true, fn: true}
	}
	if isPkgFunc(t.info, c, "io", "ReadAll") && len(c.Args) == 1 {
		// io.ReadAll(&b) or io.ReadAll(p) reads the buffer or the reader that it is given.
		if recv, typ, ptr, ok := t.concreteReader(c.Args[0]); ok && !t.freshReader(c.Args[0]) {
			return &stateOp{typ: typ, method: "ReadAll", recv: recv, ptr: ptr, write: true}
		}
		return nil
	}
	if isPkgFunc(t.info, c, "io", "Copy") && len(c.Args) == 2 {
		// io.Copy(w, &b) is b.WriteTo(w), and io.Copy(w, r) of a *strings.Reader or a
		// *bytes.Reader is r.WriteTo(w): io.Copy uses the WriterTo of its source.
		if recv, typ, ptr, ok := t.concreteReader(c.Args[1]); ok && !t.freshReader(c.Args[1]) {
			return &stateOp{typ: typ, method: "WriteTo", recv: recv, ptr: ptr, write: true, args: c.Args[:1]}
		}
		return nil
	}
	if isPkgFunc(t.info, c, "fmt", "Fprint") || isPkgFunc(t.info, c, "fmt", "Fprintln") || isPkgFunc(t.info, c, "fmt", "Fprintf") {
		if len(c.Args) == 0 {
			return nil
		}
		w := ast.Unparen(c.Args[0])
		if u, ok := w.(*ast.UnaryExpr); ok && u.Op == token.AND {
			if typ, ptr, ok := stateNamed(t.info.Types[u.X].Type); ok && !ptr {
				return &stateOp{typ: typ, method: t.callee(c).Name(), recv: u.X, write: true, args: c.Args[1:]}
			}
			return nil
		}
		if typ, ptr, ok := stateNamed(t.info.Types[w].Type); ok && ptr {
			return &stateOp{typ: typ, method: t.callee(c).Name(), recv: w, ptr: true, write: true, args: c.Args[1:]}
		}
		return nil
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 {
		return nil
	}
	if path, name, ptr := sysNamed(t.info.Types[sel.X].Type); path == "net/url" && name == "Values" && !ptr {
		// v.Set, v.Add and v.Del change the map that v is: the model gives the new map
		// (urlvalues.go).
		switch sel.Sel.Name {
		case "Set", "Add":
			return &stateOp{typ: "UrlValues", method: sel.Sel.Name, recv: sel.X, write: true, args: c.Args}
		case "Del":
			return &stateOp{typ: "UrlValues", method: "Del", recv: sel.X, write: true, args: c.Args}
		}
	}
	typ, ptr, ok := stateNamed(t.info.Types[sel.X].Type)
	if !ok {
		return nil
	}
	name := sel.Sel.Name
	if ptr && (typ == "Atomic" || typ == "SyncMap" || typ == "Once") {
		return nil // a pointer to an atomic or a sync.Map: not modelled
	}
	switch {
	case stateWriteMethods[typ][name]:
		op := &stateOp{typ: typ, method: name, recv: sel.X, ptr: ptr, write: true, args: c.Args}
		if path, n, _ := sysNamed(t.info.Types[sel.X].Type); path == "bytes" && n == "Reader" {
			op.bytes = true
		}
		if name == "Read" && len(c.Args) == 1 && (typ == "Buffer" || typ == "StrReader") {
			op.also = c.Args[0] // b.Read(p) writes p too
		}
		if name == "ReadAt" && len(c.Args) == 2 && typ == "StrReader" {
			op.also = c.Args[0] // r.ReadAt(p, off) writes p
		}
		return op
	case stateReadMethods[typ][name]:
		return &stateOp{typ: typ, method: name, recv: sel.X, ptr: ptr, args: c.Args}
	}
	return nil
}

// concreteReader tells if e is a *bytes.Buffer, a *strings.Reader or a *bytes.Reader, or the
// address of a variable of those types: the receiver of a call that reads it.
func (t *translator) concreteReader(e ast.Expr) (recv ast.Expr, typ string, ptr bool, ok bool) {
	e = ast.Unparen(e)
	ty := t.info.Types[e].Type
	if ty == nil {
		return nil, "", false, false
	}
	typ, isPtr, ok := stateNamed(ty)
	if !ok || !isPtr || (typ != "Buffer" && typ != "StrReader") {
		return nil, "", false, false
	}
	if u, isAddr := e.(*ast.UnaryExpr); isAddr && u.Op == token.AND {
		return u.X, typ, false, true
	}
	return e, typ, true, true
}

// freshReader tells if e makes a new reader that nothing else has:
// strings.NewReader(s), bytes.NewReader(b), bytes.NewBuffer(b) and bytes.NewBufferString(s).
func (t *translator) freshReader(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	return isPkgFunc(t.info, c, "strings", "NewReader") || isPkgFunc(t.info, c, "bytes", "NewReader") ||
		isPkgFunc(t.info, c, "bytes", "NewBuffer") || isPkgFunc(t.info, c, "bytes", "NewBufferString")
}

// freshSlice tells if e makes a new slice that no other name has: nil, a
// conversion, a literal, make or a call.
func (t *translator) freshSlice(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit, *ast.CallExpr:
		return true
	case *ast.Ident:
		return isNil(t.info, x)
	}
	return false
}

// slices gives the slices whose memory the call writes: the p of r.Read(p)
// (the receiver of the model) and of b.Read(p) (also). The caller sees the
// bytes in p, so p is an in-out argument, as for a direct write p[i] = v
// (issue #141).
func (op *stateOp) slices() []ast.Expr {
	var out []ast.Expr
	if op.typ == "FlagSet" {
		return nil
	}
	if op.typ == "Reader" && op.recv != nil {
		out = append(out, op.recv)
	}
	if op.also != nil {
		out = append(out, op.also)
	}
	return out
}

// sharedSync tells if the operation is on an atomic or a sync.Map that
// another goroutine can reach: the model then starts from a value that it
// does not know (Std.syncShared, an input: see lean/Go2Lean/Sync.lean).
// A Store of an atomic does not read the value, so it needs none.
func (t *translator) sharedSync(op *stateOp) bool {
	if op.typ == "Atomic" && op.method == "Store" {
		return false
	}
	return (op.typ == "Atomic" || op.typ == "SyncMap") && t.sharedPlace(op.recv)
}

// sharedPlace tells if the place e is memory that another goroutine can
// reach: it is behind a pointer (p.n, (*p).n, a field of a pointer receiver)
// or in the array of a slice (xs[i]), or it is a package-level variable. A
// local variable, a value parameter and their fields and array elements are
// not: Go copies a value, and the translator rejects go statements and a
// function literal that changes a variable around it. An expression of
// another form is shared too.
func (t *translator) sharedPlace(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[x].(*types.Var)
		return !ok || v.Parent() == t.pkg.Scope()
	case *ast.SelectorExpr:
		s := t.info.Selections[x]
		if s == nil || s.Kind() != types.FieldVal || s.Indirect() {
			return true
		}
		if _, ptr := t.info.Types[x.X].Type.Underlying().(*types.Pointer); ptr {
			return true
		}
		return t.sharedPlace(x.X)
	case *ast.IndexExpr:
		if _, arr := t.info.Types[x.X].Type.Underlying().(*types.Array); arr {
			return t.sharedPlace(x.X)
		}
		return true
	}
	return true
}

// syncRecv translates the receiver of an operation on an atomic or a
// sync.Map: a place that another goroutine can reach gets a new value of
// the world first. For an atomic that is a field of a struct that the
// function can write, the statement made the struct new before (hoistAcquire,
// issue #152), so the operation is the one of one goroutine on that value.
func (f *funcCtx) syncRecv(c *ast.CallExpr, op *stateOp, recv string) string {
	t := f.t
	place, unknown := t.atomicHavoc(c)
	switch {
	case place != nil:
		f.needIO(c)
		if !f.havocked[c] {
			t.unsupported(c, "the operation "+op.method+" of an atomic that another goroutine can reach, here (in a loop condition, a case, a defer or an argument of an operation that is not run each time): it makes the struct that holds the atomic unknown, and the model does that before the statement (put the operation in a statement of its own: v := x.Load())")
		}
		return recv
	case unknown:
		f.lockGuard(c)
	}
	if !t.sharedSync(op) {
		return recv
	}
	f.needIO(c)
	if op.typ == "SyncMap" {
		return "(← Std.syncMapShared " + atom(recv) + ")"
	}
	return "(← Std.syncShared " + atom(recv) + ")"
}

// acquire tells if the operation is an acquire in the Go memory model: it
// reads the atomic or the sync.Map, so it can see a write of another
// goroutine and the writes that came before it there. A Store or a Delete
// only writes (a release): as an Unlock, it makes no write of another
// goroutine visible.
func (op *stateOp) acquire() bool {
	switch op.typ {
	case "Atomic":
		return op.method != "Store"
	case "SyncMap":
		return op.method == "Load" || op.method == "LoadOrStore" || op.method == "LoadAndDelete"
	}
	return false
}

// lockHavoc gives the struct whose memory a call c of Lock or RLock makes
// unknown (issue #147). A Lock is an acquire: another goroutine can take the
// mutex between an Unlock and this Lock and change the memory that it guards.
// go2lean takes the memory that a mutex guards to be the struct that holds
// it, with what its fields reach (docs/trust.md): for s.mu.Lock() with s a
// pointer, *s. The call is then an in-out call of s (inoutArgs), its model
// gives s a value of a new tick of the world (Std.lockSharedPtr, an input),
// and the code after it reads and writes that value as one goroutine does.
// A mutex that no other goroutine can reach (a local variable, or a field of
// one or of a value parameter) gives nil.
//
// unknown is true when the mutex is shared but is not a field of a struct
// that the function can write: a package-level mutex, a field of a
// package-level variable, or a mutex behind a *sync.Mutex. Then go2lean does
// not know what the mutex guards (see lockGuard).
func (t *translator) lockHavoc(c *ast.CallExpr) (place ast.Expr, unknown bool) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok || (sel.Sel.Name != "Lock" && sel.Sel.Name != "RLock") {
		return nil, false
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "sync" {
		return nil, false
	}
	if path, name, _ := sysNamed(fn.Type().(*types.Signature).Recv().Type()); path != "sync" || (name != "Mutex" && name != "RWMutex") {
		return nil, false
	}
	if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
		return nil, false // a promoted method: mutexRecv rejects it
	}
	return t.guardedStruct(sel.X)
}

// atomicHavoc gives the struct whose memory an acquire c on an atomic or a
// sync.Map makes unknown (issue #152), as lockHavoc does for a Lock: another
// goroutine can write the struct and then the atomic (s.data = v, then
// s.ready.Store(true)), and a Load that sees the atomic must see the struct
// too. So s.ready.Load() with s a pointer makes *s new (hoistAcquire), and
// the Load reads the atomic of the new value. A Store is a release and makes
// nothing new. unknown is true for an atomic or a sync.Map that is shared
// but not a field of a struct that the function can write (a package-level
// variable, an element of a slice): its value is new at each operation
// (syncRecv), and lockGuard checks what it can publish.
func (t *translator) atomicHavoc(c *ast.CallExpr) (place ast.Expr, unknown bool) {
	op := t.stateOpOf(c)
	if op == nil || !op.acquire() {
		return nil, false
	}
	return t.guardedStruct(op.recv)
}

// acquireHavoc is lockHavoc or atomicHavoc: the struct that a Lock or an
// atomic acquire makes unknown.
func (t *translator) acquireHavoc(c *ast.CallExpr) (place ast.Expr, unknown bool) {
	if place, unknown := t.lockHavoc(c); place != nil || unknown {
		return place, unknown
	}
	return t.atomicHavoc(c)
}

// guardedStruct gives the struct that holds the mutex, the atomic or the
// sync.Map m, if m is memory that another goroutine can reach and is a field
// of a struct that the function can write: the place of the struct, which an
// acquire on m makes unknown. It gives nil and false for memory that no other
// goroutine can reach (a local variable, a field or an array element of one
// or of a value parameter), and nil and true for shared memory that is not
// such a field.
func (t *translator) guardedStruct(g ast.Expr) (place ast.Expr, unknown bool) {
	switch m := ast.Unparen(g).(type) {
	case *ast.Ident:
		v, ok := t.info.Uses[m].(*types.Var)
		if !ok {
			return nil, true
		}
		if v.Parent() == t.pkg.Scope() || t.isPointer(m) {
			return nil, true
		}
		return nil, false // a local mutex or atomic
	case *ast.SelectorExpr:
		if s := t.info.Selections[m]; s == nil || s.Kind() != types.FieldVal {
			return nil, true // a variable of another package
		}
		if t.isPointer(m) {
			return nil, true // a *sync.Mutex field: it can guard any memory
		}
		if !t.sharedPlace(m) {
			return nil, false
		}
		root, _ := t.placeRoot(m.X)
		if root == nil {
			return nil, true
		}
		if v, ok := t.info.Uses[root].(*types.Var); !ok || v.Parent() == t.pkg.Scope() {
			return nil, true
		}
		return m.X, false
	case *ast.IndexExpr:
		if !t.sharedPlace(m) {
			return nil, false // an element of a local array
		}
	}
	return nil, true
}

// lockGuard checks a Lock or an RLock of a shared mutex, or an acquire on a
// shared atomic or sync.Map, that is not a field of a struct that the
// function can write (acquireHavoc gives unknown). The model cannot tell what
// such a mutex guards, or what such an atomic publishes. A package-level
// variable does not change in the subset, so it guards nothing that the
// model has, unless the function reaches other memory: so the call is an
// error in a function with a parameter that can reach shared memory (a
// pointer, a slice, a map or an interface; a mutex, an atomic, a sync.Map,
// a pointer to one, an io.Writer, an io.Reader and a time.Time hold nothing
// that the model reads as plain memory).
func (f *funcCtx) lockGuard(c *ast.CallExpr) {
	t := f.t
	if _, unknown := t.acquireHavoc(c); !unknown {
		return
	}
	params := allParams(f.sig)
	if f.lit != nil && f.fd != nil {
		params = append(params, allParams(t.funcObj(f.fd).Type().(*types.Signature))...)
	}
	for _, p := range params {
		if reachesData(p.Type()) {
			if op := t.stateOpOf(c); op != nil {
				t.unsupported(c, "the operation "+op.method+" of an atomic or a sync.Map that is not a field of a struct behind a pointer (a package-level variable, or an element of a slice), in a function with the parameter "+p.Name()+
					", which can reach shared memory: go2lean takes an atomic to publish the struct that holds it, and does not know what this one publishes (another goroutine can write that memory and then the atomic; put the atomic in the struct that it publishes: see docs/trust.md)")
				return
			}
			t.unsupported(c, "a Lock of a mutex that is not a field of a struct behind a pointer (a package-level mutex, or a *sync.Mutex), in a function with the parameter "+p.Name()+
				", which can reach shared memory: go2lean takes a mutex to guard the struct that holds it, and does not know what this one guards (another goroutine can change that memory between an Unlock and a Lock; put the mutex in the struct that it guards: see docs/trust.md)")
			return
		}
	}
}

// reachesData tells if a value of type ty can reach memory that another
// goroutine can change, other than a mutex, an atomic, a sync.Map or a type
// whose model holds no memory of the program. An atomic and a sync.Map that
// another goroutine can reach have a new value at each operation (syncRecv),
// so they need no guard.
func reachesData(ty types.Type) bool {
	return dataIn(ty, false, 8)
}

// dataIn tells if a value of type ty holds plain memory that another
// goroutine can change: shared tells if the value itself is such memory (it
// is behind a pointer or in the array of a slice).
func dataIn(ty types.Type, shared bool, depth int) bool {
	if depth == 0 {
		return true
	}
	switch path, name, ptr := sysNamed(ty); path + "." + name {
	case "sync.Mutex", "sync.RWMutex", "io.Writer", "io.Reader", "time.Time":
		return false
	case "sync.Map":
		if !ptr {
			return false
		}
	}
	if typ, ptr, ok := stateNamed(ty); ok && typ == "Atomic" && !ptr {
		return false
	}
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return shared
	case *types.Signature, *types.Chan:
		return false
	case *types.Pointer:
		return dataIn(u.Elem(), true, depth-1)
	case *types.Slice:
		return dataIn(u.Elem(), true, depth-1)
	case *types.Array:
		return dataIn(u.Elem(), shared, depth-1)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if dataIn(u.Field(i).Type(), shared, depth-1) {
				return true
			}
		}
		return false
	}
	return true
}

// stateWrite gives the operation if the call writes a buffer or a builder.
func (t *translator) stateWrite(c *ast.CallExpr) *stateOp {
	if op := t.stateOpOf(c); op != nil && op.write {
		return op
	}
	return nil
}

// stateFunc gives the Lean model of an operation.
func (op *stateOp) stateFunc() string {
	s := "Std." + strings.ToLower(op.typ[:1]) + op.typ[1:] + op.method
	if op.bytes && op.method == "ReadAt" && op.ptr {
		// A nil *bytes.Reader: the model has to know the type for the text of the error.
		s = "Std.bytesReaderReadAt"
	}
	if op.typ == "Buffer" && op.method == "Grow" {
		// Whether Grow moves the unread bytes depends on the capacity, which
		// the model does not have: each Grow takes a fresh tick (#482).
		s += "IO"
	}
	if op.write && op.ptr {
		s += "P"
	}
	return s
}

// stateCall translates a call that writes a buffer to a GoM term: the
// results, and then the new receiver.
func (f *funcCtx) stateCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	op := t.stateWrite(c)
	if op == nil {
		return "", false
	}
	if t.inputCall(c) {
		f.needIO(c) // r.Read(p) of a reader of the system
	}
	if op.typ == "FlagSet" {
		return f.flagMutTerm(op), true
	}
	if op.typ == "Json" {
		return op.stateFunc() + " " + atom(f.valueAs(op.args[0], types.NewSlice(types.Typ[types.Uint8]))) + " " + atom(f.value(op.recv)), true
	}
	if op.method == "CsvWrite" {
		// The records of Write are the bytes of the buffer (Std.csvWrite): the
		// error and the buffer after WriteString, whose error is nil.
		fn := "Std.bufferWriteString"
		if op.ptr {
			fn += "P"
		}
		return "(do let r ← " + fn + " " + atom(f.value(op.recv)) + " (← Std.csvWrite " + atom(f.value(op.args[0])) + "); pure (r.2.1, r.2.2))", true
	}
	s := op.stateFunc()
	if op.typ == "Reader" && op.lead != nil && t.opaqueReader(op.lead) {
		// A reader that the program supplies can panic or exit, even if the
		// results are dropped (issue #593): the outcome models.
		s += "Result"
	}
	if op.lead != nil {
		s += " " + atom(f.asSink(op.lead, "Reader"))
	}
	s += " " + atom(f.syncRecv(c, op, f.value(op.recv)))
	switch op.method {
	case "Fprint", "Fprintln", "Fprintf":
		args := op.args
		if op.method == "Fprintf" {
			if len(args) == 0 {
				return t.unsupported(c, "this call of fmt.Fprintf"), true
			}
			s += " " + atom(f.valueAs(args[0], types.Typ[types.String]))
			args = args[1:]
		}
		if c.Ellipsis.IsValid() {
			return t.unsupported(c, "fmt."+op.method+" to a strings.Builder or a bytes.Buffer with args... (the model of the text needs each argument)"), true
		}
		if op.method == "Fprint" && len(args) == 1 {
			if text, ok := t.constantWriterText(args[0]); ok {
				return s + " [fmtArg \"string\" " + atom(stringLit(text)) + "]", true
			}
		}
		// The program can read this text, so the model must have each
		// argument (issue #790): not sysOutArgs, whose text nothing reads.
		var verbs []fmtVerb
		if op.method == "Fprintf" {
			verbs = t.constFmtVerbs(op.args[0])
		}
		list, ok := f.fmtArgs(c, op.method, args, verbs, nil)
		if !ok {
			return list, true
		}
		return s + " " + list, true
	}
	sig, _ := t.info.Types[c.Fun].Type.(*types.Signature)
	if sig != nil {
		off := 0
		if op.fn {
			off = 1 // the first parameter is the pointer
		}
		for i, a := range op.args {
			if op.method == "WriteTo" {
				s += " " + atom(f.asSink(a, "Writer"))
				continue
			}
			if i+off < sig.Params().Len() {
				if op.typ == "SyncMap" && i == 0 {
					s += " " + atom(f.syncKey(a))
					continue
				}
				if op.typ == "StrReader" && op.method == "Reset" {
					// The model takes the bytes: a string or a new slice.
					if b, ok := sig.Params().At(i + off).Type().Underlying().(*types.Basic); ok && b.Info()&types.IsString != 0 {
						s += " (GoString.toSlice " + atom(f.valueAs(a, sig.Params().At(i+off).Type())) + ")"
						continue
					}
					if !t.freshSlice(a) {
						t.unsupported(a, "the slice of bytes.Reader.Reset that another name has (the reader uses the memory of the slice, so a later write through the slice would change what it reads: pass a new slice, such as []byte(s), make([]byte, n), nil or the result of a call)")
					}
				}
				if _, isFunc := sig.Params().At(i + off).Type().Underlying().(*types.Signature); isFunc {
					// The model takes a Lean function (sync.Once.Do).
					s += " " + atom(f.funcRaw(a))
					continue
				}
				s += " " + atom(f.valueAs(a, sig.Params().At(i+off).Type()))
			}
		}
	}
	return s, true
}

// stateRead translates a call of a method that reads a buffer or a builder,
// such as b.String() and b.Len(). A pointer receiver is read through the
// pointer.
func (f *funcCtx) stateRead(c *ast.CallExpr) (string, bool) {
	op := f.t.stateOpOf(c)
	if op == nil || op.write || op.typ == "SyncMap" {
		return "", false
	}
	recv := f.value(op.recv)
	if op.typ == "Atomic" {
		return "(Std.atomicLoad " + atom(f.syncRecv(c, op, recv)) + ")", true
	}
	if op.typ == "Buffer" && op.method == "String" && op.ptr {
		// A nil *bytes.Buffer prints as "<nil>".
		return "(Std.bufferStringP " + atom(recv) + ")", true
	}
	if op.ptr {
		recv = f.deref(recv)
	}
	return "(Std." + strings.ToLower(op.typ[:1]) + op.typ[1:] + op.method + " " + atom(recv) + ")", true
}

// stateCopies records an error for a copy of a strings.Builder or a
// bytes.Buffer value: Go panics at the next write of a copied Builder, and a
// copied Buffer shares the bytes of the original, which the model does not
// have. A value is only a receiver (b.WriteString), the operand of & as the
// writer of fmt.Fprint*, or a field.
func (t *translator) stateCopies(body ast.Node) {
	var stack []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		stack = append(stack, n)
		e, ok := n.(ast.Expr)
		if !ok || len(stack) < 2 {
			return true
		}
		switch e.(type) {
		case *ast.Ident, *ast.SelectorExpr, *ast.StarExpr, *ast.IndexExpr:
		default:
			return true
		}
		if tv, ok := t.info.Types[e]; !ok || !tv.IsValue() {
			return true
		}
		typ, ptr, ok := stateNamed(t.info.Types[e].Type)
		if !ok || ptr {
			return true
		}
		switch p := stack[len(stack)-2].(type) {
		case *ast.SelectorExpr:
			if p.X == e {
				return true // b.WriteString, or a field path
			}
		case *ast.UnaryExpr:
			if p.Op == token.AND {
				return true // &b: checked where it is used
			}
		case *ast.ParenExpr:
			return true
		case *ast.ValueSpec, *ast.Field:
			return true // the declaration
		}
		t.unsupported(e, "a copy of a "+map[string]string{"Builder": "strings.Builder", "Buffer": "bytes.Buffer", "StrReader": "strings.Reader", "Atomic": "sync/atomic", "SyncMap": "sync.Map", "Once": "sync.Once"}[typ]+" value (use a pointer, or call its methods)")
		return true
	})
}

// syncMapLoad translates m.Load(k): a call with results and no new map.
func (f *funcCtx) syncMapLoad(c *ast.CallExpr) (string, bool) {
	op := f.t.stateOpOf(c)
	if op == nil || op.typ != "SyncMap" || op.write {
		return "", false
	}
	return "Std.syncMapLoad " + atom(f.syncRecv(c, op, f.value(op.recv))) + " " + atom(f.syncKey(c.Args[0])), true
}

// syncKey translates the key of a sync.Map method. The key is an `any` in
// Go; the model holds the dynamic type and the value of the basic types that
// Go compares. So the key must have a basic type that is not a float.
func (f *funcCtx) syncKey(e ast.Expr) string {
	t := f.t
	ty := types.Default(t.info.Types[e].Type)
	if b, ok := types.Unalias(ty).(*types.Basic); ok {
		name := b.Name()
		switch {
		case b.Kind() == types.Bool:
			return "(Go2Lean.SyncKey.bool " + atom(f.valueAs(e, ty)) + ")"
		case b.Kind() == types.String:
			return "(Go2Lean.SyncKey.string " + atom(f.valueAs(e, ty)) + ")"
		case b.Info()&types.IsInteger != 0 && b.Kind() != types.Uintptr && b.Kind() != types.UntypedRune:
			return "(Go2Lean.SyncKey." + name + " " + atom(f.valueAs(e, ty)) + ")"
		case b.Kind() == types.UntypedRune:
			return "(Go2Lean.SyncKey.int32 " + atom(f.valueAs(e, types.Typ[types.Int32])) + ")"
		}
	}
	return t.unsupported(e, "a sync.Map key of type "+types.TypeString(ty, t.qualifier)+" (the key must have a basic type that is not a float or a named type, so that the model knows its dynamic type)")
}

// hoistAcquire makes new, before a statement, the struct of each acquire on
// an atomic in the expressions of the statement (atomicHavoc, issue #152):
// s.ready.Load() with s a pointer gives s a value of a new tick of the world
// (Std.acquireSharedPtr, an input), and the operation in the statement then
// reads and writes that value as one goroutine does (syncRecv). lhs are the
// targets of an assignment: the statement writes them after the operation.
//
// In Go the operation is done where it is in the statement, so a read of the
// struct in the same statement could be before it, and see the old memory. So
// the statement must not read the root of the struct elsewhere (a comparison
// of the root with nil, and len and cap of it, do not read the struct). An
// operation in the right side of && or || on a struct that is not a variable
// (s.in, xs[i]) is an error too: the model would read the struct (and panic
// on a nil pointer) where Go does not.
func (f *funcCtx) hoistAcquire(ind int, lhs []ast.Expr, exprs ...ast.Expr) {
	t := f.t
	type site struct {
		c     *ast.CallExpr
		place ast.Expr
		cond  bool // in the right side of && or ||
	}
	var sites []site
	for _, e := range exprs {
		var stack []ast.Node
		ast.Inspect(e, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if _, ok := n.(*ast.FuncLit); ok {
				return false // its body is translated with its own statements
			}
			if c, ok := n.(*ast.CallExpr); ok {
				if place, _ := t.atomicHavoc(c); place != nil {
					cond := false
					for i, p := range stack {
						if b, ok := p.(*ast.BinaryExpr); ok && (b.Op == token.LAND || b.Op == token.LOR) {
							next := ast.Node(c)
							if i+1 < len(stack) {
								next = stack[i+1]
							}
							if next == b.Y {
								cond = true
							}
						}
					}
					sites = append(sites, site{c, place, cond})
				}
			}
			stack = append(stack, n)
			return true
		})
	}
	if len(sites) == 0 {
		return
	}
	if f.havocked == nil {
		f.havocked = map[*ast.CallExpr]bool{}
	}
	// The reads of an assignment target: its indexes.
	var reads []ast.Expr
	for _, l := range lhs {
		for e := l; e != nil; {
			switch x := ast.Unparen(e).(type) {
			case *ast.SelectorExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			case *ast.IndexExpr:
				reads = append(reads, x.Index)
				e = x.X
			case *ast.Ident:
				e = nil
			default:
				reads = append(reads, x)
				e = nil
			}
		}
	}
	reads = append(reads, exprs...)
	for _, s := range sites {
		f.havocked[s.c] = true
	}
	for _, s := range sites {
		root, _ := t.placeRoot(s.place)
		if root == nil {
			t.unsupported(s.c, "this atomic operation")
			return
		}
		if _, isVar := ast.Unparen(s.place).(*ast.Ident); s.cond && !isVar {
			t.unsupported(s.c, "an atomic operation on a struct that another goroutine can reach, in the right side of && or ||: it makes the struct that holds the atomic unknown, and the model does that before the statement (put the operation in an if of its own)")
			return
		}
		if use := f.otherUse(t.info.Uses[root], root, reads); use != nil {
			t.unsupported(use, "a use of "+root.Name+" in a statement with an atomic operation that makes it unknown ("+t.stateOpOf(s.c).method+"): in Go the read can be before the operation, and the model does the operation first (put the operation in a statement of its own: v := x.Load())")
			return
		}
		f.havocStmt(s.place, ind)
	}
}

// otherUse gives a use of obj in exprs, other than the identifier root, that
// reads the memory of obj: a comparison of obj with nil and len and cap of
// obj do not.
func (f *funcCtx) otherUse(obj types.Object, root *ast.Ident, exprs []ast.Expr) ast.Node {
	t := f.t
	var found ast.Node
	for _, e := range exprs {
		var stack []ast.Node
		ast.Inspect(e, func(n ast.Node) bool {
			if found != nil {
				return false
			}
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			if id, ok := n.(*ast.Ident); ok && id != root && t.info.Uses[id] == obj {
				var parent ast.Node
				for i := len(stack) - 1; i >= 0; i-- {
					if _, paren := stack[i].(*ast.ParenExpr); !paren {
						parent = stack[i]
						break
					}
				}
				switch p := parent.(type) {
				case *ast.BinaryExpr:
					if (p.Op == token.EQL || p.Op == token.NEQ) && (isNil(t.info, p.X) || isNil(t.info, p.Y)) {
						return false
					}
				case *ast.CallExpr:
					if fid, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
						if b, ok := t.info.Uses[fid].(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
							return false
						}
					}
				}
				found = id
				return false
			}
			stack = append(stack, n)
			return true
		})
	}
	return found
}

// havocStmt gives the struct at place a value of a new tick of the world: the
// acquire of an atomic that it holds (hoistAcquire). For a pointer, the value
// that it points to is new, and the pointer stays nil or not nil.
func (f *funcCtx) havocStmt(place ast.Expr, ind int) {
	fn := "Std.acquireShared"
	if f.t.isPointer(place) {
		fn = "Std.acquireSharedPtr"
	}
	if id, ok := ast.Unparen(place).(*ast.Ident); ok {
		f.line(ind, fmt.Sprintf("%s ← %s %s", f.ident(id), fn, f.ident(id)))
		return
	}
	h := f.tmp("h")
	f.line(ind, fmt.Sprintf("let %s ← %s %s", h, fn, atom(f.value(place))))
	f.assign(place, h, ind)
}
