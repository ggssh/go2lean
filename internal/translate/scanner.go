package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// The default bufio.Scanner over a fresh strings.Reader or bytes.Reader
// (issue #546; lean/Go2Lean/Scanner.lean), and os.IsNotExist
// (lean/Go2Lean/NotExist.lean).
//
// The model of the Scanner is a value that Scan returns changed
// (Std.scannerScanP), so the variable must be the one name of its pointer
// (soleNameError). The model knows the whole input: the source must be a
// strings.NewReader or a bytes.NewReader that is made in the call of
// NewScanner, so no other code reads from it or changes what it reads, and
// the model reads no file and no user reader. A custom Buffer or Split, and
// the zero Scanner, are not modelled. Text is a new string. Bytes is a view
// of the buffer that the next Scan can overwrite: it is accepted only where
// it is used at once and cannot be written (string(sc.Bytes()), len, range,
// append(x, sc.Bytes()...)).

// isScannerType tells if a type is bufio.Scanner or a pointer to one.
func isScannerType(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "bufio" && name == "Scanner"
}

// scannerMethod gives the method name if c is a call of a method of
// *bufio.Scanner.
func (t *translator) scannerMethod(c *ast.CallExpr) (string, *ast.SelectorExpr, bool) {
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return "", nil, false
	}
	fn := t.callee(c)
	if fn == nil {
		return "", nil, false
	}
	recv := fn.Type().(*types.Signature).Recv()
	if recv == nil || !isScannerType(recv.Type()) {
		return "", nil, false
	}
	return fn.Name(), sel, true
}

// scanCallIn gives the call of Scan that e is, or that e is ! of, or nil.
func (t *translator) scanCallIn(e ast.Expr) *ast.CallExpr {
	x := ast.Unparen(e)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		x = ast.Unparen(u.X)
	}
	c, ok := x.(*ast.CallExpr)
	if !ok {
		return nil
	}
	if name, _, ok := t.scannerMethod(c); ok && name == "Scan" {
		return c
	}
	return nil
}

// isNewScanner tells if e is bufio.NewScanner with a new reader: a
// strings.NewReader, or a bytes.NewReader of a new slice.
func (t *translator) isNewScanner(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	return ok && isPkgFunc(t.info, c, "bufio", "NewScanner") && len(c.Args) == 1 && t.scannerSource(c.Args[0]) == ""
}

// scannerSource gives why the argument of NewScanner is not a reader that
// the model knows, or "" if it is.
func (t *translator) scannerSource(e ast.Expr) string {
	r, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return "bufio.NewScanner of a reader other than a new strings.NewReader(s) or bytes.NewReader(b) (the model knows the bytes of those only: no file, no os.Stdin, no reader that has a name or that a program supplies)"
	}
	switch {
	case isPkgFunc(t.info, r, "strings", "NewReader") && len(r.Args) == 1:
		return ""
	case isPkgFunc(t.info, r, "bytes", "NewReader") && len(r.Args) == 1:
		if t.newSlice(r.Args[0]) {
			return ""
		}
		return "bufio.NewScanner of a bytes.NewReader of a slice that has another name (the Scanner reads the slice when it scans, and the model reads it now: use a new slice, such as []byte(s), a literal or make)"
	}
	return "bufio.NewScanner of a reader other than a new strings.NewReader(s) or bytes.NewReader(b) (the model knows the bytes of those only: no file, no os.Stdin, no reader that has a name or that a program supplies)"
}

// newSlice tells if e makes a slice that no other name has: a literal, a
// conversion, or a call whose result shares no memory.
func (t *translator) newSlice(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		return true
	case *ast.CallExpr:
		if tv, ok := t.info.Types[x.Fun]; ok && tv.IsType() {
			return true
		}
		return !t.resultShares(x)
	}
	return false
}

// scannerVarError gives why the receiver of a method of a Scanner is not a
// variable that the model can take as the one name of its Scanner.
func (t *translator) scannerVarError(body *ast.BlockStmt, recv ast.Expr) string {
	return t.soleNameError(body, recv, soleName{
		what: "a bufio.Scanner method on a Scanner",
		method: func(m string) bool {
			switch m {
			case "Scan", "Text", "Bytes", "Err":
				return true
			}
			return false
		},
		init: t.isNewScanner,
	})
}

// scanBytesOK tells if a call of Bytes is used at once and cannot be
// written: string(sc.Bytes()), len(sc.Bytes()), range sc.Bytes() and
// append(x, sc.Bytes()...).
func (f *funcCtx) scanBytesOK(c *ast.CallExpr) bool {
	if f.bytesOK == nil {
		f.bytesOK = map[*ast.CallExpr]bool{}
		var stack []ast.Node
		ast.Inspect(f.fd.Body, func(n ast.Node) bool {
			if n == nil {
				stack = stack[:len(stack)-1]
				return true
			}
			defer func() { stack = append(stack, n) }()
			call, ok := n.(*ast.CallExpr)
			if !ok || len(stack) == 0 {
				return true
			}
			if name, _, ok := f.t.scannerMethod(call); !ok || name != "Bytes" {
				return true
			}
			switch p := stack[len(stack)-1].(type) {
			case *ast.CallExpr:
				if tv, ok := f.t.info.Types[p.Fun]; ok && tv.IsType() && isString(tv.Type) && len(p.Args) == 1 && p.Args[0] == ast.Expr(call) {
					f.bytesOK[call] = true
				}
				if id, ok := ast.Unparen(p.Fun).(*ast.Ident); ok {
					if b, ok := f.t.info.Uses[id].(*types.Builtin); ok {
						switch {
						case b.Name() == "len" && len(p.Args) == 1 && p.Args[0] == ast.Expr(call):
							f.bytesOK[call] = true
						case b.Name() == "append" && p.Ellipsis.IsValid() && len(p.Args) == 2 && p.Args[1] == ast.Expr(call):
							f.bytesOK[call] = true
						}
					}
				}
			case *ast.RangeStmt:
				if p.X == ast.Expr(call) {
					f.bytesOK[call] = true
				}
			}
			return true
		})
	}
	return f.bytesOK[c]
}

// scannerCall translates bufio.NewScanner, the methods of a Scanner and
// os.IsNotExist, or gives ok false if c is not a call of one of them. A call
// of Scan that the statement translated before (hoistScan) gives its result.
func (f *funcCtx) scannerCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	if isPkgFunc(t.info, c, "bufio", "NewScanner") && len(c.Args) == 1 {
		if why := t.scannerSource(c.Args[0]); why != "" {
			return t.unsupported(c, why), true
		}
		if !f.scanInits()[c] {
			return t.unsupported(c, "bufio.NewScanner other than as the value of a local variable (the Scanner has to have one name: a parameter, a field, an argument or a return would give it another)"), true
		}
		src := ast.Unparen(c.Args[0]).(*ast.CallExpr)
		in := f.valueAs(src.Args[0], t.info.Types[src.Args[0]].Type)
		if isPkgFunc(t.info, src, "strings", "NewReader") {
			in = "(GoString.toSlice " + atom(f.valueAs(src.Args[0], types.Typ[types.String])) + ")"
		}
		return "(← Std.bufioNewScanner " + atom(in) + ")", true
	}
	if isPkgFunc(t.info, c, "os", "IsNotExist") && len(c.Args) == 1 {
		if why := f.knownErrorError(c.Args[0]); why != "" {
			return t.unsupported(c, why), true
		}
		return "(← Std.osIsNotExist " + atom(f.valueAs(c.Args[0], types.Universe.Lookup("error").Type())) + ")", true
	}
	name, sel, ok := t.scannerMethod(c)
	if !ok {
		return "", false
	}
	if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
		return t.unsupported(c, "a promoted "+name+" method"), true
	}
	switch name {
	case "Scan", "Text", "Bytes", "Err":
	default:
		return t.unsupported(c, "bufio.Scanner."+name+" (the model has the default scanner of lines: no custom Buffer or Split)"), true
	}
	if f.lit != nil {
		return t.unsupported(c, "a Scanner method in a function literal (the literal has the same pointer as the function around it)"), true
	}
	if why := t.scannerVarError(f.fd.Body, sel.X); why != "" {
		return t.unsupported(c, why), true
	}
	recv := f.value(sel.X)
	switch name {
	case "Scan":
		if r, ok := f.hoisted[c]; ok {
			return r, true
		}
		return t.unsupported(c, "Scan other than as the condition of an if or a for, a statement, the value of an assignment or a returned value (it changes the Scanner, and the model does that before the statement)"), true
	case "Text":
		return "(Std.scannerText " + f.deref(recv) + ")", true
	case "Err":
		return "(Std.scannerErr " + f.deref(recv) + ")", true
	}
	if !f.scanBytesOK(c) {
		return t.unsupported(c, "Bytes other than as string(sc.Bytes()), len(sc.Bytes()), range sc.Bytes() or append(x, sc.Bytes()...) (the next Scan can overwrite the bytes that Go returns, and a write through them changes the token; the model has a copy)"), true
	}
	return "(Std.scannerBytes " + f.deref(recv) + ")", true
}

// scanInits gives the calls of NewScanner that are the value of a local
// variable.
func (f *funcCtx) scanInits() map[*ast.CallExpr]bool {
	if f.scanInit == nil {
		f.scanInit = map[*ast.CallExpr]bool{}
		ast.Inspect(f.fd.Body, func(n ast.Node) bool {
			switch s := n.(type) {
			case *ast.AssignStmt:
				if len(s.Lhs) == 1 && len(s.Rhs) == 1 && (s.Tok == token.DEFINE || s.Tok == token.ASSIGN) {
					if _, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident); ok {
						if c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr); ok {
							f.scanInit[c] = true
						}
					}
				}
			case *ast.ValueSpec:
				if len(s.Names) == 1 && len(s.Values) == 1 {
					if c, ok := ast.Unparen(s.Values[0]).(*ast.CallExpr); ok {
						f.scanInit[c] = true
					}
				}
			}
			return true
		})
	}
	return f.scanInit
}

// hoistScan translates a call of Scan that is e, or !e, before the
// statement that has it: the call, and the write of the new Scanner. The
// call in e then gives the result (scannerCall).
func (f *funcCtx) hoistScan(e ast.Expr, ind int) {
	t := f.t
	c := t.scanCallIn(e)
	if c == nil {
		return
	}
	_, sel, _ := t.scannerMethod(c)
	if why := t.scannerVarError(f.fd.Body, sel.X); why != "" || f.lit != nil {
		return // scannerCall says why
	}
	if f.hoisted == nil {
		f.hoisted = map[*ast.CallExpr]string{}
	}
	r := f.tmp("scan")
	f.line(ind, "let "+r+" ← Std.scannerScanP "+atom(f.value(sel.X)))
	f.assign(sel.X, r+".2", ind)
	f.hoisted[c] = r + ".1"
}

// scanLoop translates for sc.Scan() { … }: the Scan is the start of the
// body, and a false result ends the loop. The measure is the unread input of
// the Scanner, which each successful Scan shortens.
func (f *funcCtx) scanLoop(s *ast.ForStmt, c *ast.CallExpr, ind int) {
	t := f.t
	_, sel, _ := t.scannerMethod(c)
	if s.Init != nil || s.Post != nil {
		t.unsupported(s, "a for loop with Scan as its condition and an init or post statement")
		return
	}
	if why := t.scannerVarError(f.fd.Body, sel.X); why != "" {
		t.unsupported(c, why)
		return
	}
	if f.lit != nil {
		t.unsupported(c, "a Scanner method in a function literal (the literal has the same pointer as the function around it)")
		return
	}
	sc := atom(f.value(sel.X))
	f.loopInd = ind
	invs, dec := f.loopContracts(s, s.Body.Lbrace, true)
	if dec == "" {
		dec = "((" + sc + ".map (fun (s : Go2Lean.Scanner) => s.remaining.length)).getD 0)"
	}
	invs = append(invs, sc+" ≠ none")
	invs = append(invs, f.retInvariants(s, s.Body, "")...)
	invs = append(f.heapLoopFrame(ind, s.Cond, s.Post, s.Body), invs...)
	invs = append(invs, f.deferInvariant(s)...)
	f.line(ind, "while true")
	f.line(ind+1, f.invariantHead())
	inv := "True"
	if len(invs) > 0 {
		inv = strings.Join(invs, " ∧\n"+strings.Repeat("  ", ind+3))
	}
	f.line(ind+2, inv)
	f.line(ind+1, f.decreasing(dec))
	f.line(ind, "do")
	f.loops++
	saved := f.switches
	f.switches = 0
	r := f.tmp("scan")
	f.line(ind+1, "let "+r+" ← Std.scannerScanP "+sc)
	f.assign(sel.X, r+".2", ind+1)
	f.line(ind+1, "if ¬ "+r+".1 then")
	f.line(ind+2, "break")
	f.block(s.Body.List, ind+1)
	f.switches = saved
	f.loops--
	f.afterLoop(s.Body, ind)
}

// knownErrorError gives why the argument of os.IsNotExist is not an error
// that the model knows, or "" if it is. The model of an error tells
// os.IsNotExist only for the errors that it represents: nil, a sentinel,
// and the errors of errors.New, fmt.Errorf and errors.Join, none of which is
// a *fs.PathError, a *os.LinkError, a *os.SyscallError or a syscall.Errno.
// The error of a file, a function that is not translated, a parameter or a
// value of an interface can be one of those, or a typed nil pointer, and the
// model would say false where Go says true (issue #546; syscall.Errno waits
// for the model of errors.Is).
func (f *funcCtx) knownErrorError(e ast.Expr) string {
	if f.knownError(e, 0) {
		return ""
	}
	return "os.IsNotExist of an error that is not nil, a sentinel, the result of errors.New, fmt.Errorf or errors.Join, or a local variable that holds one and never changes: the error of a file or of another function can be a *fs.PathError or a syscall.Errno, which the model does not represent (use errors.Is(err, fs.ErrNotExist) for the sentinel)"
}

func (f *funcCtx) knownError(e ast.Expr, depth int) bool {
	t := f.t
	if depth > 4 {
		return false
	}
	e = ast.Unparen(e)
	if isNil(t.info, e) {
		return true
	}
	if _, _, ok := t.sentinel(e); ok {
		return true
	}
	switch x := e.(type) {
	case *ast.CallExpr:
		return isPkgFunc(t.info, x, "errors", "New") || isPkgFunc(t.info, x, "fmt", "Errorf") || isPkgFunc(t.info, x, "errors", "Join")
	case *ast.Ident:
		obj, ok := t.info.Uses[x].(*types.Var)
		if !ok || obj.IsField() || obj.Parent() == nil || obj.Parent() == t.pkg.Scope() || f.mut[obj] || !isError(obj.Type()) {
			return false
		}
		// The one definition: a := known, or var a = known.
		var def ast.Expr
		ast.Inspect(f.fd.Body, func(n ast.Node) bool {
			switch s := n.(type) {
			case *ast.AssignStmt:
				if len(s.Lhs) == len(s.Rhs) {
					for i, l := range s.Lhs {
						if id, ok := l.(*ast.Ident); ok && t.info.Defs[id] == obj {
							def = s.Rhs[i]
						}
					}
				}
			case *ast.ValueSpec:
				if len(s.Values) == len(s.Names) {
					for i, id := range s.Names {
						if t.info.Defs[id] == obj {
							def = s.Values[i]
						}
					}
				}
			}
			return true
		})
		return def != nil && f.knownError(def, depth+1)
	}
	return false
}
