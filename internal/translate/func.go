package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"strings"
)

// funcCtx is the state of the translation of one function.
type funcCtx struct {
	t   *translator
	fd  *ast.FuncDecl
	sig *types.Signature

	// binderText and resultTypeText are the Lean binders of the parameters
	// and the type of the result (funcOut).
	binderText, resultTypeText string

	// lit is the function literal that this context translates, or nil
	// (see closure.go). Then fd is the function around it, and names,
	// usedNames and mut are shared with it.
	lit *ast.FuncLit
	// elemSub is the substitution of sort.Slice in its less function.
	elemSub *elemSub
	// curInd is the indent of the statement that is translated now: a
	// function literal in it has its body deeper.
	curInd int

	names     map[types.Object]string // Lean name of each parameter and local variable
	usedNames map[string]bool
	mut       map[types.Object]bool // variables that are assigned after their declaration

	// hoisted gives the result of each call of errors.As that the statement
	// translated before it (hoistAs).
	hoisted map[*ast.CallExpr]string
	// inoutWhy says why hoistInout did not make a call before its statement.
	inoutWhy map[*ast.CallExpr]string
	// pre gives the variable that holds the value of an index or map key of
	// a target of a multiple assignment, which Go evaluates before any
	// assignment happens (hoistTargets).
	pre map[ast.Expr]string
	// bytesOK and scanInit are the calls of Scanner.Bytes that are used at
	// once, and the calls of NewScanner that a local variable holds (scanner.go).
	bytesOK  map[*ast.CallExpr]bool
	scanInit map[*ast.CallExpr]bool
	// havocked has each acquire on an atomic whose struct the statement made
	// new before it (hoistAcquire).
	havocked map[*ast.CallExpr]bool

	results     []types.Object // named results, or nil
	resultNames []string       // Lean names of the results in contracts and bare returns

	paramNames map[types.Object]string // the Lean parameter names: the values at the call
	inout      []types.Object          // slice parameters that the function writes
	finalNames []string                // names of their final values in //lean:ensures

	loops    int // depth of loops
	switches int // depth of switch statements in the current loop
	// selectAt is loops and switches at the select that insideSelect looks at.
	selectAt *[2]int

	// trusted is set by //lean:trusted: the body is not translated, and the
	// contract is an axiom.
	trusted bool
	// stmtCall is the call of an expression statement: a model that gives no
	// result (see sys.go) is permitted only there.
	stmtCall *ast.CallExpr
	// envSet tells that the function has called os.Setenv or os.Unsetenv.
	envSet bool
	// mayPanic: //lean:may_panic, the contract permits a panic.
	mayPanic bool
	// io: the function reads an input and runs in GoIO (see inputs.go).
	io bool
	// heap: the function uses the heap of the marked types and runs in
	// HeapM (see heap.go). It can read inputs too: the heap has the world.
	heap bool
	// heapName and heapOldName are the Lean names of the heap in the
	// contract of a function in HeapM: the heap now, and at the call (h and
	// h0). usesOldHeap: a loop invariant reads old(…) of the heap, so the
	// body starts with let old_h ← get. heapContract: the contract reads
	// the heap (go2lean refute does not decide it).
	heapName, heapOldName string
	usesOldHeap           bool
	heapContract          bool
	// defs: the //lean:def functions that the contract calls, for the
	// default proof (ProofStub unfolds them).
	defs []string
	// recMeasure is the //lean:decreases measure of a recursive function, a
	// Nat, or "" (recursion.go).
	recMeasure string
	// recOwn is the measure of a recursive function at its call, as the
	// Lean term F.measure args.
	recOwn string
	// curLoop is the loop whose contracts are read now.
	curLoop ast.Node
	// rangeCounter is the Lean name of the iteration counter of the range
	// loop whose invariants are translated now: iterations() in a contract.
	rangeCounter string

	// deferred are the calls of the defer statements so far, as Lean
	// statements. They run before each return, the last one first.
	deferred []string
	// nestedDefers has the variables of the defer statements in a nested
	// block (declareDefers).
	nestedDefers map[*ast.DeferStmt]string
	// loopDefers has, for a loop that is not in another one, the variable of
	// the defer statements in it (declareDefers).
	loopDefers map[ast.Stmt]string
	// deferLoops has the loop of each defer statement of loopDefers.
	deferLoops map[*ast.DeferStmt]ast.Stmt

	// lastCallResult is the name of the result of the last callWithWriteBack.
	lastCallResult string

	// retVar is the Lean variable that holds the value of a return in a
	// loop, or "". A return in a loop becomes ret := some v and break, so
	// that the loop invariant can say that v satisfies the contract
	// (retPost). After the loop, the function returns v.
	retVar  string
	retPost string
	// inLoopReturn: the lines that returnStmt writes now are a return in a
	// loop.
	inLoopReturn bool
	// loopInd is the indent of the loop whose contracts are read now: a
	// value for entry(x) is saved there, before the loop.
	loopInd int

	// pure makes / and % plain Lean operations and a[i] a plain element
	// access, for a loop condition in an invariant. See forStmt.
	pure bool

	b strings.Builder
}

type funcOut struct {
	name    string
	params  []string
	text    string
	trusted bool
	// The contract, for go2lean refute: the precondition, the
	// postcondition as a function of the result, and //lean:may_panic.
	// heapContract: the contract reads the heap.
	pre, post    string
	mayPanic     bool
	heapContract bool
	defs         []string
	// The binders of the parameters and the type of the result, so that
	// go2lean check can state that one contract implies another (Func).
	binders, resultType string
	// tbinders and tparams are the binders of the type parameters of a
	// recursive function, and their names ("_" for an instance).
	tbinders, tparams []string
	// rec has the parts of the text of a recursive function, which text
	// does not have (recursion.go).
	rec recParts
}

func (t *translator) funcDecl(fd *ast.FuncDecl) funcOut {
	obj := t.info.Defs[fd.Name].(*types.Func)
	sig := obj.Type().(*types.Signature)
	f := &funcCtx{
		t:          t,
		fd:         fd,
		sig:        sig,
		names:      map[types.Object]string{},
		usedNames:  map[string]bool{},
		mut:        map[types.Object]bool{},
		paramNames: map[types.Object]string{},
		io:         t.inputs[obj],
		heap:       t.heapFuncs[obj],
	}
	for n := range t.funcNames {
		f.usedNames[leanName(n)] = true
	}
	// A parameter or a local with the name of a type of the package would
	// hide the type in the binders and the namespace of its methods (issue
	// #270): declare gives it another name.
	for _, n := range t.pkg.Scope().Names() {
		if _, ok := t.pkg.Scope().Lookup(n).(*types.TypeName); ok {
			f.usedNames[leanName(n)] = true
		}
	}
	name := t.funcLeanName(obj)
	t.ns = recvNamed(sig)
	defer func() { t.ns = nil }()
	if t.monoSuffix != "" {
		name += "_" + t.monoSuffix
	}

	// Type parameters: implicit, with instances for the zero value and ==.
	// An instance of a function with union constraints has none.
	var tbinders, tparams []string
	tpl := sig.TypeParams()
	if sig.RecvTypeParams().Len() > 0 {
		tpl = sig.RecvTypeParams()
	}
	if tpl != nil && tpl.Len() > 0 && t.typeSubst == nil {
		var names, insts []string
		for i := 0; i < tpl.Len(); i++ {
			tp := tpl.At(i)
			names = append(names, leanName(tp.Obj().Name()))
			f.usedNames[leanName(tp.Obj().Name())] = true
			insts = append(insts, t.constraintInstances(tp, fd)...)
		}
		tbinders = append([]string{"{" + strings.Join(names, " ") + " : Type}"}, insts...)
		tparams = append(names, make([]string, len(insts))...)
		for i := len(names); i < len(tparams); i++ {
			tparams[i] = "_"
		}
	}

	// Parameters, with the receiver first.
	var params, binders []string
	allPs := allParams(sig)
	t.checkReflectParams(fd, sig, allPs)
	for i, p := range allPs {
		n := f.declare(p, p.Name(), i)
		f.paramNames[p] = n
		params = append(params, n)
		binders = append(binders, fmt.Sprintf("(%s : %s)", n, t.leanType(p.Type(), fd)))
	}
	for _, i := range t.inout[obj] {
		f.inout = append(f.inout, allPs[i])
		f.finalNames = append(f.finalNames, f.paramNames[allPs[i]]+"'")
	}
	resTypes := []string{}
	for i := 0; i < sig.Results().Len(); i++ {
		resTypes = append(resTypes, t.leanType(sig.Results().At(i).Type(), fd.Type))
	}
	for _, p := range f.inout {
		resTypes = append(resTypes, t.leanType(p.Type(), fd))
	}
	resultType := "Unit"
	switch len(resTypes) {
	case 0:
	case 1:
		resultType = resTypes[0]
	default:
		resultType = "(" + strings.Join(resTypes, " × ") + ")"
	}

	f.binderText = strings.Join(append(append([]string{}, tbinders...), binders...), " ")
	f.resultTypeText = resultType

	t.checkHeapUses(fd)
	t.checkStateUses(fd)
	t.checkHeapOrder(fd)
	t.checkDefUses(fd.Body)
	f.findMutable()
	for _, p := range f.inout {
		f.mut[p] = true
	}
	f.checkAliasing()
	f.checkPackageResults()
	f.checkNetInterfaceWrites()
	f.checkReslice()
	f.checkSortLess()
	f.checkRecursionPanic()
	f.checkFlags()
	if !f.trusted {
		// (f.trusted comes later, from the contract, so a trusted body gets here.)
		t.trustedBody = docHas(fd.Doc, "//lean:trusted")
		t.checkFmtHooks(f.fd.Body)
		t.trustedBody = false
	}
	if docHas(fd.Doc, "//lean:trusted") {
		f.checkTrustedResult()
		f.checkTrustedWrites()
		f.checkTrustedLate()
		f.checkTrustedMethods()
	} else {
		t.checkHandOut(fd.Body)
	}
	f.checkParamWrites(fd.Body, allPs)
	f.t.stateCopies(f.fd.Body)
	f.checkBig(f.fd.Body)
	f.checkAppendRet()
	f.checkMutexUse(fd.Body)

	// The names of the heap in the contract (issue #90): h now, h0 at the
	// call.
	if f.heap {
		f.heapName = f.declare(nil, "h", 0)
		f.heapOldName = f.declare(nil, "h0", 0)
	}

	// Contracts. They must be read before the body, because the results
	// are added to the function scope.
	requires, ensures := f.contracts()
	f.checkRecursive()
	if f.trusted {
		return f.trustedDecl(name, tbinders, binders, tparams, params, resultType, requires, ensures)
	}

	// Body. A parameter that the function changes gets a mutable copy with
	// its own name, so that old(p) in a loop invariant can name the value at
	// the call.
	for i, p := range params {
		if f.mut[allPs[i]] {
			n := f.declare(allPs[i], allPs[i].Name(), i)
			f.line(1, fmt.Sprintf("let mut %s := %s", n, p))
		}
	}
	for i, r := range f.results {
		f.line(1, fmt.Sprintf("let mut %s : %s := %s", f.resultNames[i], t.leanType(r.Type(), fd), t.zero(r.Type(), fd)))
	}
	f.declareDefers(fd.Body)
	if returnInLoop(fd.Body) && len(f.inout) == 0 && !hasDefer(fd.Body) {
		f.retVar = f.tmp("ret")
		f.line(1, fmt.Sprintf("let mut %s : Option %s := none", f.retVar, atom(resultType)))
		if post := conj(ensures); post != "True" {
			if f.heapContract {
				t.heapNeeds(fd, "a return in a loop of a function whose contract reads the heap (the invariant of the loop would need the contract at each heap; return after the loop)")
			}
			pats := append([]string{}, f.resultNames...)
			pat := "()"
			switch len(pats) {
			case 0:
			case 1:
				pat = pats[0]
			default:
				pat = "(" + strings.Join(pats, ", ") + ")"
			}
			f.retPost = fmt.Sprintf("(match %s with | none => True | some %s => %s)", f.retVar, pat, post)
		}
	}
	f.block(fd.Body.List, 1)
	if sig.Results().Len() == 0 && !terminates(fd.Body.List) {
		f.runDeferred(1)
	}
	if sig.Results().Len() == 0 {
		if len(f.inout) > 0 {
			f.line(1, "return "+tuple(f.inoutValues()))
		} else {
			f.line(1, "pure ()")
		}
	} else if !terminates(fd.Body.List) {
		f.line(1, `throw (.panic "unreachable")`)
	}

	var b strings.Builder
	recv := ""
	if sig.Recv() != nil {
		recv = fmt.Sprintf("(%s %s) ", sig.Recv().Name(), types.TypeString(sig.Recv().Type(), t.qualifier))
	}
	pos := t.fset.Position(fd.Pos())
	from := ""
	if l := t.lifted[fd.Name.Name]; l != nil && sig.Recv() == nil {
		from = ", a function literal in " + l.outer
	}
	fmt.Fprintf(&b, "/-- `func %s%s%s` (%s:%d)%s -/\n", recv, fd.Name.Name,
		strings.TrimPrefix(types.TypeString(sig, t.qualifier), "func"), filepath.Base(pos.Filename), pos.Line, from)
	fmt.Fprintf(&b, "def %s", name)
	for _, bd := range append(tbinders, binders...) {
		b.WriteString(" " + bd)
	}
	fmt.Fprintf(&b, " : %s %s := do\n", f.monad(), atom(resultType))
	if f.usesOldHeap {
		// The heap at the call, for old(…) in a loop invariant.
		b.WriteString("  let old_h ← get\n")
	}
	b.WriteString(f.b.String())
	if t.rec[obj] != nil {
		return f.withContract(funcOut{name: name, params: params, tbinders: tbinders, tparams: tparams,
			rec: f.recText(name, b.String(), tbinders, binders, tparams, params, resultType, requires, ensures)}, requires, ensures)
	}

	b.WriteString(f.specText(name, tbinders, binders, tparams, params, requires, ensures))
	return f.withContract(funcOut{name: name, params: append(tparams, params...), text: b.String()}, requires, ensures)
}

// withContract adds the contract to the output of a function, as
// specText writes it.
func (f *funcCtx) withContract(out funcOut, requires, ensures []string) funcOut {
	out.pre = conj(requires)
	out.post = fmt.Sprintf("fun %s => %s", f.resultPattern(conj(ensures)), conj(ensures))
	out.mayPanic = f.mayPanic
	out.heapContract = f.heapContract
	out.defs = f.defs
	out.binders, out.resultType = f.binderText, f.resultTypeText
	return out
}

// resultPattern is the pattern of the results in the postcondition post:
// _ if post is True.
func (f *funcCtx) resultPattern(post string) string {
	pats := append(append([]string{}, f.resultNames...), f.finalNames...)
	if post == "True" || len(pats) == 0 {
		return "_"
	}
	if len(pats) == 1 {
		return pats[0]
	}
	return "(" + strings.Join(pats, ", ") + ")"
}

// declare gives a variable a Lean name that is not used yet in the function.
// Go can shadow a name in an inner block, and Lean let-bindings do not end
// at the end of a Go block, so each Go variable gets its own Lean name.
func (f *funcCtx) declare(obj types.Object, goName string, index int) string {
	base := goName
	if base == "" || base == "_" {
		base = fmt.Sprintf("arg%d", index)
	}
	n := leanName(base)
	for i := 1; f.usedNames[n] || binderName.MatchString(base) && i == 1; i++ {
		n = leanName(fmt.Sprintf("%s_%d", base, i))
	}
	f.usedNames[n] = true
	if obj != nil {
		f.names[obj] = n
	}
	return n
}

// deferStmt records a defer statement. Go evaluates the function and its
// arguments at the defer statement, and runs the call when the function
// returns. The model runs it before each return; it does not run it on a
// panic, which ends the program in the model (recover is not supported).
//
// A defer in a nested block that is not in a loop runs at most once, so its
// call goes to a variable of its own, which does nothing until then
// (declareDefers). The order of the code is the order of the defer
// statements that ran, as no loop and no goto goes back.
//
// The defer statements in a loop can run any number of times. They have one
// variable for the whole loop, the outermost one: each adds its call before
// the calls that the variable has, so the last one runs first. The call of
// the variable is in f.deferred from the start of the loop (startLoop), for a
// return in the loop before the defer statement.
func (f *funcCtx) deferStmt(s *ast.DeferStmt, ind int) {
	t := f.t
	if ind != 1 {
		v, ok := f.nestedDefers[s]
		if !ok {
			t.unsupported(s, "defer in a function with goto or in a function literal (put the code in a function of its own)")
			f.insideCall(s.Call, ind)
			return
		}
		loop := f.deferLoops[s]
		if fn := t.callee(s.Call); loop != nil && fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "sync" {
			t.unsupported(s, "defer of "+t.callName(s.Call)+" in a loop (go2lean does not count the calls of a mutex or a wait group in a loop: call it at the end of the pass, or put the body of the loop in a function of its own)")
			return
		}
		n := len(f.deferred)
		f.deferStmtAt(s, ind)
		if len(f.deferred) > n && loop != nil {
			f.line(ind, fmt.Sprintf("%s := (do %s; pure ()) :: %s", v, f.deferred[n], v))
			f.deferred = f.deferred[:n]
			return
		}
		if len(f.deferred) > n {
			f.line(ind, fmt.Sprintf("%s := (do %s; pure ())", v, f.deferred[n]))
			f.deferred = append(f.deferred[:n], "let _ ← "+v)
		}
		return
	}
	f.deferStmtAt(s, ind)
}

// startLoop adds the calls that the loop s defers to f.deferred.
func (f *funcCtx) startLoop(s ast.Stmt) {
	if v, ok := f.loopDefers[s]; ok {
		run := "runDefers"
		if f.mayPanic {
			run = "runDefersMayPanic"
		}
		f.deferred = append(f.deferred, "let _ ← "+run+" "+v)
	}
}

// deferInvariant says, in the invariant of the loop s, that the calls that it
// deferred do not panic: the loop changes the variable that has them. HeapM has
// no such statement, as a call can depend on the heap at the return.
func (f *funcCtx) deferInvariant(s ast.Stmt) []string {
	defers := defersIn(s)
	if len(defers) == 0 || f.mayPanic || f.heap || f.nestedDefers[defers[0]] == "" {
		return nil
	}
	return []string{"DefersOk " + f.nestedDefers[defers[0]]}
}

// declareDefers declares a variable for each defer statement of the body in
// a nested block, and one for each outermost loop with a defer statement: the
// calls that they defer, or nothing.
func (f *funcCtx) declareDefers(body *ast.BlockStmt) {
	f.nestedDefers = map[*ast.DeferStmt]string{}
	f.loopDefers = map[ast.Stmt]string{}
	f.deferLoops = map[*ast.DeferStmt]ast.Stmt{}
	top := map[ast.Stmt]bool{}
	for _, s := range body.List {
		top[s] = true
	}
	if hasGoto(body) {
		return
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			loop := n.(ast.Stmt)
			for _, s := range defersIn(loop) {
				if f.loopDefers[loop] == "" {
					v := f.tmp("df")
					f.line(1, fmt.Sprintf("let mut %s : List (%s Unit) := []", v, f.monad()))
					f.loopDefers[loop] = v
				}
				f.nestedDefers[s], f.deferLoops[s] = f.loopDefers[loop], loop
			}
			return false
		case *ast.DeferStmt:
			if !top[n] {
				v := f.tmp("df")
				f.line(1, fmt.Sprintf("let mut %s : %s Unit := pure ()", v, f.monad()))
				f.nestedDefers[n] = v
			}
		}
		return true
	})
}

// defersIn gives the defer statements in s, other than in a function literal.
func defersIn(s ast.Stmt) []*ast.DeferStmt {
	var out []*ast.DeferStmt
	ast.Inspect(s, func(n ast.Node) bool {
		if d, ok := n.(*ast.DeferStmt); ok {
			out = append(out, d)
		}
		_, lit := n.(*ast.FuncLit)
		return !lit
	})
	return out
}

// hasGoto tells if there is a goto in the body, a loop included.
func hasGoto(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if b, ok := n.(*ast.BranchStmt); ok && b.Tok == token.GOTO {
			found = true
		}
		return !found
	})
	return found
}

// deferStmtAt evaluates the arguments of a defer statement and adds its call
// to f.deferred.
func (f *funcCtx) deferStmtAt(s *ast.DeferStmt, ind int) {
	t := f.t
	call := s.Call
	if fn := t.callee(call); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "sync" {
		if place, _ := t.lockHavoc(call); place != nil {
			t.unsupported(s, "defer of a Lock of a mutex that another goroutine can reach (the lock makes the struct that holds it unknown, and the model has no write after the return)")
			return
		}
		// A deferred call of a mutex: the receiver is evaluated here.
		if term, _, ok := f.sysCall(call); ok {
			if parts := strings.SplitN(term, " ", 2); len(parts) == 2 {
				tn := f.tmp("d")
				f.line(ind, fmt.Sprintf("let %s := %s", tn, parts[1]))
				f.deferred = append(f.deferred, "let _ ← "+parts[0]+" "+tn)
			}
		}
		return
	}
	if fn := t.callee(call); fn != nil && fn.Pkg() != nil && fn.Pkg() != t.pkg && len(t.inoutArgs(call)) == 0 {
		// A deferred call of a model of Sys.lean or Os.lean (defer f.Close()):
		// the arguments are evaluated here.
		if term, _, ok := f.sysCall(call); ok {
			// A GoM term is a description of the call, so the let evaluates
			// the arguments here and the call runs at the return.
			tn := f.tmp("d")
			f.line(ind, fmt.Sprintf("let %s := %s", tn, term))
			f.deferred = append(f.deferred, "let _ ← "+tn)
			return
		}
	}
	if len(t.inoutArgs(call)) > 0 {
		t.unsupported(s, "defer of a call that writes a slice or pointer argument")
		return
	}
	fn := t.calledFunc(call)
	if fn == nil {
		t.unsupported(s, t.deferReason(call))
		f.insideCall(call, ind)
		return
	}
	effect := t.heapEff[fn.Origin()]
	if t.depHeap(fn) != nil || effect != nil && effect.imports {
		t.unsupportedIn(s, "defer of a cross-package heap call", issuePackageHeap)
		return
	}
	if t.isInputFunc(fn) {
		f.needIO(call)
	}
	if unnamedRecv(fn) {
		t.unsupported(s, "defer of a method of a type that has no name")
		return
	}
	term := t.funcLeanName(fn)
	if t.deferOfPackageVar(call, fn) {
		t.unsupportedShared(call, "a method with a pointer receiver on a value (it takes the address of the value)", RuleHeap)
		return
	}
	if w := f.writeAfterDefer(s, fn); w != nil {
		what := "a deferred call of " + fn.Name() + " with a slice, a map, a pointer or another value that can hold one, in a function that writes such memory after the defer"
		t.unsupportedFix(s, what,
			fmt.Sprintf("%s (line %d): in Go the deferred call sees the write, and the model gives it the memory as it is at the defer (issue #971)", what, t.fset.Position(w.Pos()).Line),
			"Make the call before each return in place of the defer, or defer a call with only numbers and strings.")
		return
	}
	if len(call.Args) == 1 {
		if tup, ok := t.info.Types[call.Args[0]].Type.(*types.Tuple); ok && tup.Len() > 1 {
			t.unsupported(call, "f(g()) with a multi-value g")
			return
		}
	}
	for _, v := range f.deferArgs(call, fn) {
		tn := f.tmp("d")
		f.line(ind, fmt.Sprintf("let %s := %s", tn, v))
		term += " " + tn
	}
	f.deferred = append(f.deferred, "let _ ← "+term)
}

// deferArgs gives the Lean values of the receiver and the arguments of a
// deferred call of fn. As in a call (callArgs), each has the type of its
// parameter, and the arguments of a ... parameter are one slice.
func (f *funcCtx) deferArgs(call *ast.CallExpr, fn *types.Func) []string {
	t := f.t
	var out []string
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && fn.Type().(*types.Signature).Recv() != nil {
		out = append(out, strip(f.value(sel.X)))
	}
	sig, ok := t.typeOf(call.Fun).(*types.Signature) // with the type arguments of the call
	if !ok {
		sig = fn.Type().(*types.Signature)
	}
	params := sig.Params()
	n := len(call.Args)
	pack := sig.Variadic() && !call.Ellipsis.IsValid()
	if pack {
		n = params.Len() - 1
	}
	for i, a := range call.Args[:n] {
		v := strip(f.valueAs(a, params.At(i).Type()))
		if t.info.Types[a].Value != nil {
			// A let gives a number with no type the type Nat.
			v = fmt.Sprintf("(%s : %s)", v, t.leanType(params.At(i).Type(), a))
		}
		out = append(out, v)
	}
	if pack {
		st := params.At(n).Type().(*types.Slice)
		var elems []string
		for _, a := range call.Args[n:] {
			elems = append(elems, f.valueAs(a, st.Elem()))
		}
		out = append(out, fmt.Sprintf("(Slice.ofList [%s] : %s)", strings.Join(elems, ", "), t.leanType(st, call)))
	}
	return out
}

// deferReason says what a deferred call with no model calls.
func (t *translator) deferReason(call *ast.CallExpr) string {
	fun := ast.Unparen(call.Fun)
	if _, ok := fun.(*ast.FuncLit); ok {
		return "defer of a function literal (put the code before each return, or in a function of its own)"
	}
	if fn := t.callee(call); fn != nil && fn.Pkg() != nil && fn.Pkg() != t.pkg {
		return "defer of " + t.callName(call) + ", which has no model as a deferred call"
	}
	if tv := t.info.Types[fun]; tv.IsBuiltin() {
		return "defer of the built-in function " + types.ExprString(fun)
	}
	return "defer of a call of the function value " + types.ExprString(fun) + " (call it before each return)"
}

// runDeferred writes the deferred calls, the last one first.
func (f *funcCtx) runDeferred(ind int) {
	for i := len(f.deferred) - 1; i >= 0; i-- {
		f.line(ind, f.deferred[i])
	}
}

// monad gives the Lean monad of the function: GoIO if it reads an input
// (see inputs.go), else GoM.
func (f *funcCtx) monad() string {
	if f.heap {
		return "(HeapM " + f.t.memName() + ")"
	}
	if f.io {
		return "GoIO"
	}
	return "GoM"
}

// invariantHead starts the invariant of a loop. In GoIO the invariant also
// takes the world, which no contract names.
func (f *funcCtx) invariantHead() string {
	if f.heap {
		// The heap: a measure of a list walk reads it (heapMeasure).
		return "invariant done _h =>"
	}
	if f.io {
		return "invariant done _w =>"
	}
	return "invariant done =>"
}

// heapLoopFrame gives the default frame of a loop of a function in HeapM
// (loopFrame), and writes the line that gets the heap at the start of the
// loop. It gives nothing for a function that does not use the heap.
func (f *funcCtx) heapLoopFrame(ind int, parts ...ast.Node) []string {
	if !f.heap {
		return nil
	}
	entry := f.tmp("loop_h")
	fr := f.loopFrame(entry, parts...)
	if len(fr) == 0 {
		return nil
	}
	f.line(ind, fmt.Sprintf("let %s ← get", entry))
	for i, p := range fr {
		fr[i] = "(" + p + ")"
	}
	return fr
}

// decreasing gives the decreasing clause of a loop: it binds the heap _h
// if the measure reads it (heapMeasure).
func (f *funcCtx) decreasing(dec string) string {
	if f.heap && (strings.Contains(dec, "_h.") || strings.Contains(dec, " _h ")) {
		return "decreasing _h => " + dec
	}
	return "decreasing " + dec
}

// specText gives the contract of a function as a Lean definition F.spec.
func (f *funcCtx) specText(name string, tbinders, binders, tparams, params []string, requires, ensures []string) string {
	var b strings.Builder
	fd := f.fd
	// The contract.
	pre := conj(requires)
	post := conj(ensures)
	fmt.Fprintf(&b, "\n/-- The contract of `%s`. -/\n", fd.Name.Name)
	fmt.Fprintf(&b, "abbrev %s.spec : Prop :=\n", name)
	call := name
	// Name the type arguments: Lean cannot infer a type that only the
	// result has.
	for _, tp := range tparams {
		if tp != "_" {
			call += fmt.Sprintf(" (%s := %s)", tp, tp)
		}
	}
	for _, p := range params {
		call += " " + p
	}
	resPat := f.resultPattern(post)
	if f.heap {
		return b.String() + f.heapSpecText(call, tbinders, binders, pre, post, resPat)
	}
	// With //lean:may_panic, the error postcondition is True: the function
	// can panic, and the postcondition is true if it returns.
	postFn := fmt.Sprintf("fun %s => %s", resPat, post)
	if f.io {
		// GoIO: the assertions take the world, and the contract holds for
		// each world at the call (inputs.go).
		pre = "fun _ => " + pre
		postFn = fmt.Sprintf("fun %s _ => %s", resPat, post)
	}
	if f.mayPanic {
		postFn += "; fun _ => True"
	}
	if all := append(tbinders, binders...); len(all) > 0 {
		fmt.Fprintf(&b, "  ∀ %s,\n", strings.Join(all, " "))
		fmt.Fprintf(&b, "    ⦃ %s ⦄ %s ⦃ %s ⦄\n", pre, call, postFn)
	} else {
		fmt.Fprintf(&b, "  ⦃ %s ⦄ %s ⦃ %s ⦄\n", pre, call, postFn)
	}
	return b.String()
}

// heapSpecText gives the triple of the contract of a function in HeapM
// (issue #90): for each heap h0 at the call,
//
//	⦃ fun h => h = h0 ∧ P ⦄ F args ⦃ fun r h => Q ∧ frame ⦄
//
// P reads the heap h at the call, Q reads the heap h after it and, in
// old(…), the heap h0 at the call. The frame is the default frame of the
// function (frameText): the stores that it does not change.
func (f *funcCtx) heapSpecText(call string, tbinders, binders []string, pre, post, resPat string) string {
	t := f.t
	var b strings.Builder
	h, h0 := f.heapName, f.heapOldName
	eff := t.heapEff[t.funcObj(f.fd)]
	if eff == nil {
		eff = newHeapEffect()
	}
	frame := t.frameText(eff, f.io, h, h0)
	all := append(append(append([]string{}, tbinders...), binders...), fmt.Sprintf("(%s : %s)", h0, t.memName()))
	fmt.Fprintf(&b, "  ∀ %s,\n", strings.Join(all, " "))
	fmt.Fprintf(&b, "    ⦃ fun %s => %s = %s ∧ %s ⦄ %s\n", h, h, h0, atom(pre), call)
	fmt.Fprintf(&b, "    ⦃ fun %s %s => %s", resPat, h, atom(post))
	if len(frame) == 0 {
		b.WriteString(" ∧ True")
	}
	for _, fr := range frame {
		fmt.Fprintf(&b, " ∧\n        %s", atom(fr))
	}
	if f.mayPanic {
		b.WriteString("; fun _ => True")
	}
	b.WriteString(" ⦄\n")
	return b.String()
}

// trustedDecl translates a function with //lean:trusted: an opaque Lean
// function, its contract, and the axiom that the contract holds. The axiom
// check lists each such axiom, so a trusted contract is never hidden.
func (f *funcCtx) trustedDecl(name string, tbinders, binders, tparams, params []string, resultType string,
	requires, ensures []string) funcOut {
	t := f.t
	fd := f.fd
	sig := f.sig
	var b strings.Builder
	pos := t.fset.Position(fd.Pos())
	fmt.Fprintf(&b, "/-- `func %s%s` (%s:%d), trusted: go2lean did not translate its body. -/\n",
		fd.Name.Name, strings.TrimPrefix(types.TypeString(sig, t.qualifier), "func"), filepath.Base(pos.Filename), pos.Line)
	fmt.Fprintf(&b, "opaque %s", name)
	for _, bd := range append(append([]string{}, tbinders...), binders...) {
		b.WriteString(" " + bd)
	}
	// The compiled code is a placeholder (issue #144): go2lean refute does
	// not decide with the witness of a trusted function.
	fmt.Fprintf(&b, " : %s %s :=\n  placeholder %q fun _ => default\n", f.monad(), atom(resultType), name)
	b.WriteString(f.specText(name, tbinders, binders, tparams, params, requires, ensures))
	fmt.Fprintf(&b, "\n/-- The contract of `%s` is trusted (//lean:trusted). -/\n", fd.Name.Name)
	fmt.Fprintf(&b, "axiom %s.trusted : %s.spec\ngo_spec %s.trusted\n", name, name, name)
	return f.withContract(funcOut{name: name, params: append(tparams, params...), text: b.String(), trusted: true}, requires, ensures)
}

// inoutValues gives the current values of the slice parameters that the
// function writes.
func (f *funcCtx) inoutValues() []string {
	var vs []string
	for _, p := range f.inout {
		vs = append(vs, f.names[p])
	}
	return vs
}

// tmp gives a new name for a temporary value.
func (f *funcCtx) tmp(base string) string { return f.declare(nil, base, 0) }

// findMutable finds the variables that are assigned after their declaration.
// They become `let mut` in Lean.
func (f *funcCtx) findMutable() {
	mark := func(e ast.Expr) {
		for {
			switch x := e.(type) {
			case *ast.Ident:
				if o := f.t.info.Uses[x]; o != nil {
					f.mut[o] = true
				}
				return
			case *ast.SelectorExpr:
				if f.t.isHeapPtrExpr(x.X) {
					return // a write of the heap (issue #90)
				}
				e = x.X
			case *ast.ParenExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.StarExpr:
				if f.t.isHeapPtrExpr(x.X) {
					return
				}
				e = x.X
			case *ast.SliceExpr:
				e = x.X // a part of a slice that a call writes
			case *ast.UnaryExpr:
				if x.Op != token.AND {
					return
				}
				e = x.X // &x as an argument that a call writes
			default:
				return
			}
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch s := n.(type) {
		case *ast.CallExpr:
			if id, ok := ast.Unparen(s.Fun).(*ast.Ident); ok && id.Name == "delete" && len(s.Args) > 0 {
				mark(s.Args[0])
			}
			if isBuiltinCall(f.t.info, s, "copy") && len(s.Args) == 2 {
				mark(s.Args[0]) // copy(dst, src) gives the new dst
			}
			// errors.As(err, &v) writes v.
			if isPkgFunc(f.t.info, s, "errors", "As") && len(s.Args) == 2 {
				if u, ok := ast.Unparen(s.Args[1]).(*ast.UnaryExpr); ok && u.Op == token.AND {
					mark(u.X)
				}
			}
			if place, _ := f.t.acquireHavoc(s); place != nil {
				mark(place) // a Lock or an atomic acquire makes the struct new (issues #147, #152)
			}
			if name, sel, ok := f.t.scannerMethod(s); ok && name == "Scan" {
				mark(sel.X) // sc.Scan() gives the new Scanner
			}
			if f.t.isRegexpLongest(s) {
				mark(ast.Unparen(s.Fun).(*ast.SelectorExpr).X) // re.Longest() gives the new re
			}
			if op := f.t.stateWrite(s); op != nil {
				mark(op.recv)
				if op.also != nil {
					mark(op.also) // b.Read(p[i:]) writes p
				}
				for _, e := range op.extra {
					mark(e)
				}
			}
			if callee := f.t.calledFunc(s); callee != nil {
				args := s.Args
				if sel, ok := ast.Unparen(s.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
					args = append([]ast.Expr{sel.X}, args...)
				}
				for _, i := range f.t.inoutOf(callee) {
					if i < len(args) && i != packedParam(s, callee) {
						mark(f.t.inoutArg(args[i]))
					}
				}
			}
		case *ast.AssignStmt:
			for _, l := range s.Lhs {
				if s.Tok == token.DEFINE {
					// := assigns to a variable that is already declared in the same scope.
					if id, ok := l.(*ast.Ident); ok && f.t.info.Defs[id] == nil {
						mark(id)
					}
					continue
				}
				mark(l)
			}
		case *ast.IncDecStmt:
			mark(s.X)
		}
		return true
	})
}

func (f *funcCtx) line(indent int, s string) {
	if f.inLoopReturn && strings.HasPrefix(s, "return ") {
		f.line(indent, fmt.Sprintf("%s := some %s", f.retVar, atom(strings.TrimPrefix(s, "return "))))
		s = "break"
	}
	f.b.WriteString(strings.Repeat("  ", indent))
	f.b.WriteString(s)
	f.b.WriteString("\n")
}

// block translates a list of statements. An empty block becomes `pure ()`.
func (f *funcCtx) block(list []ast.Stmt, ind int) {
	start := f.b.Len()
	for _, s := range list {
		f.stmt(s, ind)
	}
	if f.b.Len() == start {
		f.line(ind, "pure ()")
	}
}

func (f *funcCtx) stmt(s ast.Stmt, ind int) {
	t := f.t
	f.curInd = ind
	switch s := s.(type) {
	case *ast.EmptyStmt:
	case *ast.BlockStmt:
		f.block(s.List, ind)
	case *ast.DeclStmt:
		f.declStmt(s, ind)
	case *ast.AssignStmt:
		lhs, direct := s.Lhs, onlyCall(s.Rhs)
		var reads []ast.Expr
		if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
			lhs, direct, reads = nil, nil, s.Lhs // x op= e reads x
		}
		f.hoistAcquire(ind, lhs, append(reads, s.Rhs...)...)
		f.hoistInout(ind, direct, lhs, append(reads, s.Rhs...)...)
		f.assignStmt(s, ind)
	case *ast.IncDecStmt:
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		f.bindIndexes(s.X, ind)
		f.assign(s.X, f.binop(op, s.X, &ast.BasicLit{Kind: token.INT, Value: "1"}, t.info.Types[s.X].Type, s), ind)
	case *ast.ExprStmt:
		call, ok := ast.Unparen(s.X).(*ast.CallExpr)
		if u, recv := ast.Unparen(s.X).(*ast.UnaryExpr); recv && u.Op == token.ARROW {
			f.value(u) // the error for a channel
			return
		}
		if !ok {
			t.unsupported(s, "expression statement")
			return
		}
		f.hoistAcquire(ind, nil, call)
		f.hoistInout(ind, call, nil, call)
		if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "panic" {
				f.line(ind, "throw "+f.panicValue(call))
				return
			}
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "delete" {
				f.deleteStmt(call, ind)
				return
			}
		}
		if f.longestStmt(call, ind) {
			return
		}
		if t.scanCallIn(call) != nil {
			f.hoistScan(call, ind)
			if _, ok := f.hoisted[t.scanCallIn(call)]; !ok {
				f.scannerCall(call)
			}
			return
		}
		if n := len(f.t.inoutArgs(call)); n > 0 {
			f.callWithWriteBack(call, nil, ind)
			return
		}
		if t.errorsAsIn(call) != nil {
			f.hoistAs(call, ind)
			return
		}
		f.stmtCall = call
		f.line(ind, "let _ ← "+f.callTerm(call))
	case *ast.ReturnStmt:
		f.returnStmt(s, ind)
	case *ast.IfStmt:
		f.ifStmt(s, ind)
	case *ast.ForStmt:
		f.startLoop(s)
		f.forStmt(s, ind)
	case *ast.SwitchStmt:
		f.switchStmt(s, ind)
	case *ast.BranchStmt:
		switch {
		case s.Label != nil:
			t.unsupported(s, "labels")
		case s.Tok == token.BREAK && f.breaksSelect():
			// The select around it has the error.
		case s.Tok == token.BREAK && f.switches > 0:
			t.unsupported(s, "break in a switch")
		case (s.Tok == token.BREAK || s.Tok == token.CONTINUE) && f.loops > 0:
			f.line(ind, s.Tok.String())
		default:
			t.unsupported(s, s.Tok.String())
		}
	case *ast.RangeStmt:
		f.startLoop(s)
		f.rangeStmt(s, ind)
	case *ast.GoStmt:
		t.unsupported(s, "go statements")
		f.insideCall(s.Call, ind)
	case *ast.SendStmt:
		t.unsupported(s, "channels")
		f.inside(func() { f.value(s.Chan) })
		f.inside(func() { f.value(s.Value) })
	case *ast.SelectStmt:
		t.unsupported(s, "channels")
		f.insideSelect(s, ind)
	case *ast.DeferStmt:
		f.deferStmt(s, ind)
	case *ast.LabeledStmt:
		t.unsupported(s, "labels")
		f.inside(func() { f.stmt(s.Stmt, ind) })
	case *ast.TypeSwitchStmt:
		f.typeSwitch(s, ind)
	default:
		t.unsupported(s, fmt.Sprintf("statement %T", s))
	}
}

// deleteStmt translates delete(m, k).
func (f *funcCtx) deleteStmt(call *ast.CallExpr, ind int) {
	m, k := call.Args[0], call.Args[1]
	f.bindIndexes(m, ind)
	if !f.t.inMapEntry(m) {
		f.assign(m, "("+atom(f.value(m))+".erase "+atom(f.value(k))+")", ind)
		return
	}
	// delete(m[j], k): if m has no entry j, Go does nothing, and a write
	// back would add the entry (issue #1002). Then m[j] has no key k.
	mv, kv := f.tmp("m"), f.tmp("k")
	f.line(ind, fmt.Sprintf("let %s := %s", mv, strip(f.value(m))))
	f.line(ind, fmt.Sprintf("let %s := %s", kv, strip(f.value(k))))
	f.line(ind, fmt.Sprintf("if %s.has %s then", mv, kv))
	f.assign(m, fmt.Sprintf("(%s.erase %s)", mv, kv), ind+1)
}

// bindIndexes evaluates the base, each index and each key of the place e that
// has a call, in order, before the statement that reads and writes e:
// s[k()]++ and next(n).v++ call the function once.
func (f *funcCtx) bindIndexes(e ast.Expr, ind int) {
	switch x := ast.Unparen(e).(type) {
	case *ast.SelectorExpr:
		f.bindIndexes(x.X, ind)
	case *ast.SliceExpr:
		f.bindIndexes(x.X, ind)
	case *ast.StarExpr:
		f.bindIndexes(x.X, ind)
	case *ast.IndexExpr:
		f.bindIndexes(x.X, ind)
		if hasCall(f.t.info, x.Index) {
			f.bindIndex(x.Index, ind)
		}
	default:
		// Another place in the result of a call is an error (path).
		if isHeapPtr(f.t.typeOf(x)) && hasCall(f.t.info, x) {
			f.bindIndex(x, ind)
		}
	}
}

// changes tells whether the expression e calls a function that changes the
// heap or a package-level variable, so that two calls can differ.
func (t *translator) changes(e ast.Expr) bool {
	eff := t.heapEffectOf(e)
	return eff.imports || len(eff.vars)+len(eff.writes)+len(eff.allocs) > 0
}

// twoValues tells whether two evaluations of the expression e can differ: it
// calls a function that changes the program or reads an input.
func (t *translator) twoValues(e ast.Expr) bool {
	found := t.changes(e)
	ast.Inspect(e, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && !found {
			callee := t.calledFunc(c)
			found = t.inputCall(c) || callee != nil && t.isInputFunc(callee)
		}
		return !found
	})
	return found
}

// sameValue tells whether a and b have the same text and the same value: the
// two s[k()] of s[k()] = append(s[k()][:0], v) are two elements.
func (t *translator) sameValue(a, b ast.Expr) bool {
	return types.ExprString(a) == types.ExprString(b) && !t.twoValues(a)
}

// bindIndex gives the value of the operand i of a place a name, for each use
// of i in the statement.
func (f *funcCtx) bindIndex(i ast.Expr, ind int) {
	delete(f.pre, i)
	tn := f.tmp("i")
	f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(f.value(i))))
	if f.pre == nil {
		f.pre = map[ast.Expr]string{}
	}
	f.pre[i] = tn
}

// inMapEntry tells whether the place e is in an entry of a map. A place
// behind a pointer is not: a missing entry has a nil pointer, which panics.
func (t *translator) inMapEntry(e ast.Expr) bool {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			if isMap(t.typeOf(x.X)) {
				return true
			}
			e = x.X
		case *ast.SliceExpr:
			e = x.X
		default:
			return false
		}
	}
}

func (f *funcCtx) declStmt(s *ast.DeclStmt, ind int) {
	g := s.Decl.(*ast.GenDecl)
	switch g.Tok {
	case token.CONST:
		return // folded where used
	case token.VAR:
	default:
		f.t.unsupported(s, "local type declarations")
		return
	}
	for _, sp := range g.Specs {
		vs := sp.(*ast.ValueSpec)
		f.hoistAcquire(ind, nil, vs.Values...)
		f.hoistInout(ind, nil, nil, vs.Values...)
		for i, id := range vs.Names {
			obj := f.t.info.Defs[id]
			if obj == nil || id.Name == "_" {
				if i < len(vs.Values) {
					f.line(ind, "let _ := "+f.value(vs.Values[i]))
				}
				continue
			}
			v := f.t.zero(obj.Type(), id)
			if i < len(vs.Values) {
				if len(vs.Values) != len(vs.Names) {
					f.t.unsupported(vs, "var with a multi-value call")
					return
				}
				v = f.valueAs(vs.Values[i], obj.Type())
			}
			f.let(obj, id, v, ind)
		}
	}
}

// let declares a new local variable.
func (f *funcCtx) let(obj types.Object, at ast.Node, value string, ind int) {
	n := f.declare(obj, obj.Name(), 0)
	kw := "let"
	if f.mut[obj] {
		kw = "let mut"
	}
	// Only a checked Lookup local has this type. General *flag.Flag
	// values would allow an untracked alias of the registered flag.
	if f.flagLookupLocal(obj, at) {
		f.line(ind, fmt.Sprintf("let %s : Option Go2Lean.Flag := %s", n, strip(value)))
		return
	}
	f.line(ind, fmt.Sprintf("%s %s : %s := %s", kw, n, f.t.leanType(obj.Type(), at), strip(value)))
}

func (f *funcCtx) assignStmt(s *ast.AssignStmt, ind int) {
	t := f.t
	switch s.Tok {
	case token.DEFINE, token.ASSIGN:
	default:
		// x op= e
		op := map[token.Token]token.Token{
			token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL,
			token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM, token.AND_ASSIGN: token.AND,
			token.OR_ASSIGN: token.OR, token.XOR_ASSIGN: token.XOR, token.SHL_ASSIGN: token.SHL,
			token.SHR_ASSIGN: token.SHR, token.AND_NOT_ASSIGN: token.AND_NOT,
		}[s.Tok]
		f.bindIndexes(s.Lhs[0], ind)
		f.assign(s.Lhs[0], f.binop(op, s.Lhs[0], s.Rhs[0], t.info.Types[s.Lhs[0]].Type, s), ind)
		return
	}

	if !f.checkHeapAssign(s) {
		return
	}
	if len(s.Lhs) == 1 {
		// Go calls the functions of the target first: one can change the
		// program, read an input, print, panic or exit (issue #1029).
		f.bindIndexes(s.Lhs[0], ind)
	}
	if f.swapIdiom(s, ind) || f.appendStmt(s, ind) {
		return
	}
	if call, ok := f.blankCall(s); ok {
		// _, _ = fmt.Fprintf(w, …): the results are dropped.
		f.stmtCall = call
		f.line(ind, "let _ ← "+f.callTerm(call))
		return
	}
	if !f.hoistTargets(s, ind) {
		return
	}
	if len(s.Rhs) == 1 {
		f.hoistAs(s.Rhs[0], ind)
		f.hoistScan(s.Rhs[0], ind)
		if call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr); ok && len(t.inoutArgs(call)) > 0 {
			f.callWithWriteBack(call, s, ind)
			return
		}
	}

	// target i is new (declared here) or existing.
	isNew := func(l ast.Expr) types.Object {
		if s.Tok != token.DEFINE {
			return nil
		}
		if id, ok := l.(*ast.Ident); ok {
			return t.info.Defs[id]
		}
		return nil
	}
	isBlank := func(l ast.Expr) bool {
		id, ok := l.(*ast.Ident)
		return ok && id.Name == "_"
	}

	// v, ok := m[k]
	if len(s.Lhs) == 2 && len(s.Rhs) == 1 {
		if ix, ok := ast.Unparen(s.Rhs[0]).(*ast.IndexExpr); ok && isMap(t.info.Types[ix.X].Type) {
			// The term reads the map and the key two times.
			for _, e := range []ast.Expr{ix.X, ix.Index} {
				if hasCall(t.info, e) {
					f.bindIndex(e, ind)
				}
			}
			r := f.tmp("r")
			m, k := atom(f.value(ix.X)), atom(f.value(ix.Index))
			mt := t.info.Types[ix.X].Type.Underlying().(*types.Map)
			find := fmt.Sprintf("%s.find %s", m, k)
			if !t.defaultIsZero(mt.Elem()) {
				find = strings.TrimSuffix(strings.TrimPrefix(t.mapFind(m, k, mt, ix), "("), ")")
			}
			f.line(ind, fmt.Sprintf("let %s := (%s, %s.has %s)", r, find, m, k))
			for i, l := range s.Lhs {
				v := r + proj(i, 2)
				switch {
				case isBlank(l):
				case isNew(l) != nil:
					f.let(isNew(l), l, v, ind)
				default:
					f.assign(l, v, ind)
				}
			}
			return
		}
	}

	// v, ok := x.(T)
	if len(s.Lhs) == 2 && len(s.Rhs) == 1 {
		if ta, ok := ast.Unparen(s.Rhs[0]).(*ast.TypeAssertExpr); ok && t.dynSubject(t.info.Types[ta.X].Type) {
			m, ok := f.assertOk(ta, isBlank(s.Lhs[0]))
			if !ok {
				return
			}
			r := f.tmp("r")
			f.line(ind, fmt.Sprintf("let %s := %s", r, m))
			for i, l := range s.Lhs {
				v := r + proj(i, 2)
				switch {
				case isBlank(l):
				case isNew(l) != nil:
					f.let(isNew(l), l, v, ind)
				default:
					f.assign(l, v, ind)
				}
			}
			return
		}
		if ta, ok := ast.Unparen(s.Rhs[0]).(*ast.TypeAssertExpr); ok {
			named, ok := t.info.Types[ta.Type].Type.(*types.Named)
			if t.ifaceOf(t.info.Types[ta.X].Type) == nil || !ok {
				t.unsupported(s, "this type assertion")
				return
			}
			r := f.tmp("r")
			zero := "default"
			if !t.defaultIsZero(named) {
				zero = t.zero(named, ta)
			}
			f.line(ind, fmt.Sprintf("let %s := match %s with | .%s v => (v, true) | _ => (%s, false)",
				r, atom(f.value(ta.X)), leanName(named.Obj().Name()), zero))
			for i, l := range s.Lhs {
				v := r + proj(i, 2)
				switch {
				case isBlank(l):
				case isNew(l) != nil:
					f.let(isNew(l), l, v, ind)
				default:
					f.assign(l, v, ind)
				}
			}
			return
		}
	}

	if len(s.Rhs) == 1 && len(s.Lhs) > 1 {
		// a, b := f(x)
		call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
		if !ok {
			t.unsupported(s, "this multi-value assignment")
			return
		}
		r := f.tmp("r")
		f.line(ind, fmt.Sprintf("let %s ← %s", r, f.callTerm(call)))
		res, _ := t.info.Types[call].Type.(*types.Tuple)
		for i, l := range s.Lhs {
			v := r + proj(i, len(s.Lhs))
			switch {
			case isBlank(l):
			case isNew(l) != nil:
				f.let(isNew(l), l, v, ind)
			default:
				// A result for a variable of an interface type (issue #805).
				if lt := t.lhsType(l); lt != nil && res != nil && i < res.Len() && types.IsInterface(lt) && !types.Identical(t.substType(res.At(i).Type()), lt) {
					if t.ifaceOf(lt) == nil {
						t.unsupported(l, "a result of type "+types.TypeString(res.At(i).Type(), t.qualifier)+" for a variable of type "+types.TypeString(lt, t.qualifier)+" in a multi-value assignment")
						return
					}
					v = t.convertInterface(l, v, res.At(i).Type(), lt)
				}
				f.assign(l, v, ind)
			}
		}
		return
	}

	if len(s.Lhs) == 1 {
		l := s.Lhs[0]
		switch {
		case isBlank(l):
			f.line(ind, "let _ := "+f.value(s.Rhs[0]))
		case isNew(l) != nil:
			f.let(isNew(l), l, f.valueAs(s.Rhs[0], isNew(l).Type()), ind)
		default:
			f.assign(l, f.valueAs(s.Rhs[0], t.info.Types[l].Type), ind)
		}
		return
	}

	allNew := true
	for _, l := range s.Lhs {
		if isNew(l) == nil && !isBlank(l) {
			allNew = false
		}
	}
	if allNew {
		// Each new variable has its own Lean name, so the right-hand sides
		// cannot name them.
		for i, l := range s.Lhs {
			if isBlank(l) {
				f.line(ind, "let _ := "+f.value(s.Rhs[i]))
			} else {
				f.let(isNew(l), l, f.value(s.Rhs[i]), ind)
			}
		}
		return
	}

	// a, b = b, a: Go evaluates all the right-hand sides first.
	// A value for a variable that is not new has the type of the variable:
	// an interface variable takes a value of a concrete type (issue #805).
	vals := make([]string, len(s.Rhs))
	for i, r := range s.Rhs {
		tn := f.tmp("t")
		v := f.value(r)
		if l := s.Lhs[i]; !isBlank(l) && isNew(l) == nil {
			if lt := t.lhsType(l); lt != nil {
				v = f.valueAs(r, lt)
			}
		}
		f.line(ind, fmt.Sprintf("let %s := %s", tn, v))
		vals[i] = tn
	}
	for i, l := range s.Lhs {
		switch {
		case isBlank(l):
		case isNew(l) != nil:
			f.let(isNew(l), l, vals[i], ind)
		default:
			f.assign(l, vals[i], ind)
		}
	}
}

// step is one step of an assignment path: a field, a slice element, a map
// entry, or the value that a pointer points to.
type step struct {
	kind  byte // 'f' field, 'i' index, 'm' map key, 'd' dereference
	name  string
	index string
}

// path splits an assignment target into its root variable and the steps
// to the part that changes. An index with an effect is evaluated first, as
// in Go.
func (f *funcCtx) path(l ast.Expr, ind int) (*ast.Ident, []step, bool) {
	t := f.t
	switch x := ast.Unparen(l).(type) {
	case *ast.Ident:
		return x, nil, true
	case *ast.SelectorExpr:
		if t.flagSetUsage(x) {
			t.unsupported(x, "the Usage callback of flag.FlagSet")
			return nil, nil, false
		}
		root, steps, ok := f.path(x.X, ind)
		if t.isPointer(x.X) {
			steps = append(steps, step{kind: 'd'})
		}
		return root, append(steps, step{kind: 'f', name: leanField(x.Sel.Name)}), ok
	case *ast.IndexExpr:
		if se := f.t.partOf(x.X); se != nil {
			// a[lo:hi][k] = v: an alias b := a[lo:hi] (issue #86) is the
			// part, and its element k is the element lo + k of a.
			root, steps, ok := f.path(se.X, ind)
			tn := f.tmp("i")
			f.line(ind, fmt.Sprintf("let %s ← %s", tn, f.partIdx(se, atom(f.value(se.X)), x.Index)))
			return root, append(steps, step{kind: 'i', index: tn}), ok
		}
		root, steps, ok := f.path(x.X, ind)
		i := f.value(x.Index)
		if strings.Contains(i, "(←") {
			tn := f.tmp("i")
			f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(i)))
			i = tn
		}
		kind := byte('i')
		if isMap(t.info.Types[x.X].Type) {
			kind = 'm'
		}
		return root, append(steps, step{kind: kind, index: atom(i)}), ok
	case *ast.StarExpr:
		root, steps, ok := f.path(x.X, ind)
		return root, append(steps, step{kind: 'd'}), ok
	}
	return nil, nil, false
}

// hoistTargets evaluates, before a multiple assignment, the index and map
// key operands of its targets, as Go does (Assignment statements: the
// operands of index expressions and pointer indirections on the left are
// evaluated first, then the assignments happen left to right), so that
// i, a[i] = 1, 2 indexes with the i from before. It reports false, after an
// error, for a target whose slice, map or pointer is itself a target of the
// statement: that operand would have to be saved too.
func (f *funcCtx) hoistTargets(s *ast.AssignStmt, ind int) bool {
	if s.Tok != token.ASSIGN || len(s.Lhs) < 2 {
		return true
	}
	t := f.t
	plain := map[types.Object]bool{}
	for _, l := range s.Lhs {
		if id, ok := ast.Unparen(l).(*ast.Ident); ok && id.Name != "_" {
			plain[t.info.Uses[id]] = true
		}
	}
	// stable: no assignment of the statement changes the value of e.
	stable := func(e ast.Expr) bool {
		ok := true
		ast.Inspect(e, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.Ident:
				if _, isVar := t.info.Uses[n].(*types.Var); isVar && plain[t.info.Uses[n]] {
					ok = false
				}
			case nil, *ast.BasicLit, *ast.BinaryExpr, *ast.ParenExpr, *ast.UnaryExpr:
			default:
				ok = false
			}
			return ok
		})
		return ok
	}
	for i, l := range s.Lhs {
		if f.throughTarget(l, s.Lhs[:i]) {
			t.unsupported(s, "a multiple assignment that assigns a place and, through it, a slice, map or pointer target (Go writes the old value of the place: write one assignment for each)")
			return false
		}
		var walk func(e ast.Expr) (ref bool)
		walk = func(e ast.Expr) bool {
			switch x := ast.Unparen(e).(type) {
			case *ast.Ident:
				return false
			case *ast.SelectorExpr:
				ref := walk(x.X)
				if t.isPointer(x.X) {
					return true
				}
				return ref
			case *ast.StarExpr:
				walk(x.X)
				return true
			case *ast.IndexExpr:
				ref := walk(x.X)
				if x.Index != nil && t.info.Types[x.Index].Value == nil && !stable(x.Index) {
					f.bindIndex(x.Index, ind)
				}
				switch t.info.Types[x.X].Type.Underlying().(type) {
				case *types.Array:
					return ref
				}
				return true
			}
			return false
		}
		if _, isID := ast.Unparen(l).(*ast.Ident); isID {
			continue
		}
		if walk(l) {
			if root, _, ok := f.pathRoot(l); ok && plain[t.info.Uses[root]] {
				t.unsupported(s, "a multiple assignment that assigns a variable and, through it, a slice, map or pointer target (write one assignment for each)")
				return false
			}
		}
	}
	return true
}

// throughTarget tells whether the target l goes through a slice, a map or a
// pointer that one of the targets before it can hold: s[0], s[0][1] = a, 2.
func (f *funcCtx) throughTarget(l ast.Expr, before []ast.Expr) bool {
	for {
		var x ast.Expr
		switch l := ast.Unparen(l).(type) {
		case *ast.SelectorExpr:
			x = l.X
		case *ast.IndexExpr:
			x = l.X
		case *ast.SliceExpr:
			x = l.X
		case *ast.StarExpr:
			x = l.X
		default:
			return false
		}
		if ty := f.t.typeOf(x); ty != nil {
			switch ty.Underlying().(type) {
			case *types.Slice, *types.Map, *types.Pointer:
				_, steps := f.placeSteps(x)
				for _, b := range before {
					if _, sb := f.placeSteps(b); len(sb) <= len(steps) && f.overlap(b, x) {
						return true
					}
				}
			}
		}
		l = x
	}
}

// pathRoot gives the root variable of a path such as c.entries[i].val.
func (f *funcCtx) pathRoot(e ast.Expr) (*ast.Ident, bool, bool) {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.Ident:
			return x, true, true
		case *ast.SelectorExpr:
			e = x.X
		case *ast.IndexExpr:
			e = x.X
		case *ast.SliceExpr:
			e = x.X // a[lo:hi][k] (issue #86)
		case *ast.StarExpr:
			e = x.X
		default:
			return nil, false, false
		}
	}
}

// update gives a GoM term that changes the part of cur at the steps to value.
func update(cur string, steps []step, value string, depth int) string {
	if len(steps) == 0 {
		return "pure " + atom(value)
	}
	st := steps[0]
	v := fmt.Sprintf("s%d", depth)
	switch st.kind {
	case 'f':
		if len(steps) == 1 {
			return fmt.Sprintf("pure { %s with %s := %s }", cur, st.name, strip(value))
		}
		return fmt.Sprintf("(do return { %s with %s := (← %s) })", cur, st.name, update(cur+"."+st.name, steps[1:], value, depth+1))
	case 'm':
		// Go does not permit m[k].f = v: an entry is not addressable. It
		// permits a write through a slice or a pointer in an entry,
		// m[k].items[0] = v: the model writes the value of the entry.
		if len(steps) > 1 {
			return fmt.Sprintf("(do %s.insert %s (← %s))", atom(cur), st.index, update(fmt.Sprintf("(%s.find %s)", atom(cur), st.index), steps[1:], value, depth+1))
		}
		return fmt.Sprintf("%s.insert %s %s", atom(cur), st.index, atom(strip(value)))
	case 'i':
		if len(steps) == 1 {
			return fmt.Sprintf("%s.set %s %s", atom(cur), st.index, atom(strip(value)))
		}
		return fmt.Sprintf("Slice.modify %s %s (fun %s => %s)", atom(cur), st.index, v, update(v, steps[1:], value, depth+1))
	default:
		return fmt.Sprintf("Ptr.modify %s (fun %s => %s)", atom(cur), v, update(v, steps[1:], value, depth+1))
	}
}

// assign translates an assignment to a variable, or to a part of one.
func (f *funcCtx) assign(l ast.Expr, value string, ind int) {
	if f.stateAssign(l, value, ind) {
		return // a package-level variable that changes (issue #134)
	}
	if id, ok := ast.Unparen(l).(*ast.Ident); ok {
		f.line(ind, fmt.Sprintf("%s := %s", f.ident(id), strip(value)))
		return
	}
	if f.heapAssign(l, value, ind) {
		return // a write of a node of the heap (issue #90)
	}
	if strings.Contains(value, "(←") {
		// Go evaluates the value before the assignment.
		tn := f.tmp("v")
		f.line(ind, fmt.Sprintf("let %s := %s", tn, strip(value)))
		value = tn
	}
	root, steps, ok := f.path(l, ind)
	if !ok {
		f.t.unsupported(l, "assignment to this expression")
		return
	}
	base := f.ident(root)
	onlyFields := true
	for _, st := range steps {
		if st.kind != 'f' {
			onlyFields = false
		}
	}
	if onlyFields {
		// p.a.b = v  →  p := { p with a := { p.a with b := v } }
		v := strip(value)
		for i := len(steps) - 1; i >= 0; i-- {
			obj := base
			for _, s := range steps[:i] {
				obj += "." + s.name
			}
			v = fmt.Sprintf("{ %s with %s := %s }", obj, steps[i].name, v)
		}
		f.line(ind, fmt.Sprintf("%s := %s", base, v))
		return
	}
	f.line(ind, fmt.Sprintf("%s ← %s", base, update(base, steps, value, 0)))
}

// swapIdiom translates a[i], a[j] = a[j], a[i] to a swap, which keeps the
// fact that the result is a permutation.
func (f *funcCtx) swapIdiom(s *ast.AssignStmt, ind int) bool {
	if s.Tok != token.ASSIGN || len(s.Lhs) != 2 || len(s.Rhs) != 2 {
		return false
	}
	idx := func(e ast.Expr) (*ast.Ident, ast.Expr, bool) {
		ix, ok := ast.Unparen(e).(*ast.IndexExpr)
		if !ok {
			return nil, nil, false
		}
		if isMap(f.t.info.Types[ix.X].Type) {
			return nil, nil, false // a map has no swap: the general case
		}
		id, ok := ast.Unparen(ix.X).(*ast.Ident)
		return id, ix.Index, ok
	}
	same := func(a, b ast.Expr) bool { return types.ExprString(a) == types.ExprString(b) }
	a1, i1, ok1 := idx(s.Lhs[0])
	a2, i2, ok2 := idx(s.Lhs[1])
	b1, j1, ok3 := idx(s.Rhs[0])
	b2, j2, ok4 := idx(s.Rhs[1])
	if !(ok1 && ok2 && ok3 && ok4) || f.t.stateIdent(a1) != nil || a1.Name != a2.Name || a1.Name != b1.Name || a1.Name != b2.Name ||
		!same(i1, j2) || !same(i2, j1) || hasCall(f.t.info, i1) || hasCall(f.t.info, i2) {
		return false
	}
	a := f.ident(a1)
	f.line(ind, fmt.Sprintf("%s ← %s.swap %s %s", a, a, atom(f.value(i1)), atom(f.value(i2))))
	return true
}

// appendValue gives the value of append(a, x, y) as pushes on the value of
// a, for a move that checkAliasing accepts (issue #87). The values to
// append are evaluated first, in order, as Go does.
func (f *funcCtx) appendValue(call *ast.CallExpr, ind int) string {
	cur := f.value(call.Args[0])
	for _, x := range call.Args[1:] {
		v := f.tmp("v")
		f.line(ind, fmt.Sprintf("let %s := %s", v, strip(f.value(x))))
		cur = fmt.Sprintf("(← %s.push %s)", atom(cur), v)
	}
	return cur
}

// appendStmt translates a = append(a, x, y), with the same variable a, to
// pushes. Other uses of append can share memory between two slices.
func (f *funcCtx) appendStmt(s *ast.AssignStmt, ind int) bool {
	if s.Tok != token.ASSIGN || len(s.Lhs) != 1 || len(s.Rhs) != 1 {
		return false
	}
	call, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if b, ok := f.t.info.Uses[fn].(*types.Builtin); !ok || b.Name() != "append" {
		return false
	}
	if len(call.Args) == 0 {
		f.t.unsupportedShared(s, "this use of append", f.ruleOfAppend(call))
		return true
	}
	spread := call.Ellipsis.IsValid()
	if spread && types.ExprString(s.Lhs[0]) != types.ExprString(call.Args[0]) {
		// c = append(a, b...) with c not a: c can share the memory of a.
		f.t.unsupportedShared(s, "append(a, b...) to a different slice: the two slices can share memory", f.ruleOfAppend(call))
		return true
	}
	l, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident)
	if !ok || f.t.stateIdent(l) != nil {
		// x.f = append(x.f, v): the field has one owner, so this is the
		// same as for a variable. A package-level variable that changes is
		// a field of the state (issue #134).
		if types.ExprString(s.Lhs[0]) == types.ExprString(call.Args[0]) && f.t.twoValues(s.Lhs[0]) {
			// s[next()] = append(s[next()], v): two elements.
			f.t.unsupported(s, "append to a place with an index that calls a function that changes the program or reads an input (Go calls it two times: write the index to a variable)")
			return true
		}
		if spread {
			// x.f = append(x.f, b...) (issue #94): the elements of b are
			// copied, so x.f shares no memory with b.
			v := f.tmp("v")
			f.line(ind, fmt.Sprintf("let %s := %s", v, strip(f.spreadValue(call.Args[1]))))
			f.assign(s.Lhs[0], fmt.Sprintf("(← %s.pushAll %s)", atom(f.value(s.Lhs[0])), v), ind)
			return true
		}
		if types.ExprString(s.Lhs[0]) != types.ExprString(call.Args[0]) {
			if rule := f.ruleOfAppend(call); rule != RuleMove {
				f.t.unsupportedShared(s, "append to a different slice: the two slices can share memory", rule)
				return true
			}
			// A move (issue #87): x.f = append(a, v), with a not used
			// after it.
			f.assign(s.Lhs[0], f.appendValue(call, ind), ind)
			return true
		}
		cur := f.value(s.Lhs[0])
		for _, x := range call.Args[1:] {
			v := f.tmp("v")
			f.line(ind, fmt.Sprintf("let %s := %s", v, strip(f.value(x))))
			cur = fmt.Sprintf("(← %s.push %s)", atom(cur), v)
		}
		f.assign(s.Lhs[0], cur, ind)
		return true
	}
	src, ok := ast.Unparen(call.Args[0]).(*ast.Ident)
	if !ok || f.t.info.Uses[src] != f.t.info.Uses[l] {
		if rule := f.ruleOfAppend(call); rule != RuleMove {
			f.t.unsupportedShared(s, "append to a different slice: the two slices can share memory", rule)
			return true
		}
		// A move (issue #87): b = append(a, v), with a not used after it.
		f.assign(s.Lhs[0], f.appendValue(call, ind), ind)
		return true
	}
	if _, isParam := f.paramNames[f.t.info.Uses[l]]; isParam && (f.t.info.Uses[l] != f.appendParam() || !f.appendWrites()) {
		f.t.unsupportedShared(s, "append to a slice parameter: the result can share memory with the caller's slice", RuleSummary)
		return true
	}
	a := f.ident(l)
	if spread {
		// a = append(a, b...) (issue #94). b is read before the write, as
		// Go does, so b can be a.
		f.line(ind, fmt.Sprintf("%s ← %s.pushAll %s", a, a, atom(f.spreadValue(call.Args[1]))))
		return true
	}
	if len(call.Args) > 2 && refersTo(f.t.info, call.Args[2:], map[types.Object]bool{f.t.info.Uses[l]: true}) {
		// a = append(a, 1, len(a)): Go evaluates the values before the
		// append, so a later value reads the old a.
		f.assign(s.Lhs[0], f.appendValue(call, ind), ind)
		return true
	}
	for _, x := range call.Args[1:] {
		f.line(ind, fmt.Sprintf("%s ← %s.push %s", a, a, atom(f.value(x))))
	}
	return true
}

// spreadValue gives the value of b in append(a, b...) as a slice: b itself,
// or the bytes of b if it is a string (append(p, s...) for a []byte p).
func (f *funcCtx) spreadValue(b ast.Expr) string {
	if bt, ok := f.t.typeOf(b).Underlying().(*types.Basic); ok && bt.Info()&types.IsString != 0 {
		return "(GoString.toSlice " + atom(f.value(b)) + ")"
	}
	return f.value(b)
}

// inoutArgs gives the arguments of a call that the callee writes (see
// findInOut), with the receiver as argument 0.
func (t *translator) inoutArgs(call *ast.CallExpr) []ast.Expr {
	if place, _ := t.lockHavoc(call); place != nil {
		// s.mu.Lock() makes *s unknown (issue #147): it writes s.
		return []ast.Expr{place}
	}
	if op := t.stateWrite(call); op != nil {
		out := []ast.Expr{op.recv}
		if op.also != nil {
			out = append(out, op.also)
		}
		return append(out, op.extra...)
	}
	if isBuiltinCall(t.info, call, "copy") && len(call.Args) == 2 {
		// copy(dst, src) writes dst (its first argument): the model gives the
		// new dst after the count (Slice.copyInto).
		return []ast.Expr{call.Args[0]}
	}
	callee := t.calledFunc(call)
	if callee == nil {
		return nil
	}
	args := call.Args
	if sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr); ok && callee.Type().(*types.Signature).Recv() != nil {
		args = append([]ast.Expr{sel.X}, args...)
	}
	var out []ast.Expr
	inout := t.inoutOf(callee)
	if bi, ok := t.bigInout(call); ok {
		inout = bi // a big.Int method: not the receiver if it is new
	}
	for _, i := range inout {
		if i < len(args) && i != packedParam(call, callee) {
			out = append(out, t.inoutArg(args[i]))
		}
	}
	return out
}

// callWithWriteBack translates a call of a function that writes some of its
// slice arguments: the function returns their final values after its
// results, and they go back to the variables. as is the assignment of the
// results, or nil.
func (f *funcCtx) callWithWriteBack(call *ast.CallExpr, as *ast.AssignStmt, ind int) {
	t := f.t
	nres := t.resultCount(call)
	args := t.inoutArgs(call)
	total := nres + len(args)
	f.checkBorrows(call, args)
	if t.stateWrite(call) != nil {
		for _, a := range args {
			f.bindIndexes(a, ind) // s[k()].b.WriteString(x) calls k once
		}
	}
	r := f.tmp("r")
	f.lastCallResult = r
	f.line(ind, fmt.Sprintf("let %s ← %s", r, f.callTerm(call)))
	for k, a := range args {
		if _, isPart := ast.Unparen(a).(*ast.SliceExpr); t.stateWrite(call) != nil && !isPart {
			// A variable, or a field of a struct: b.buf.WriteString(s).
			f.assign(a, r+proj(nres+k, total), ind)
			continue
		}
		// A place (issue #85): a field, an element, a part of a slice or
		// the address of a place. checkBorrows accepted it.
		if b, _, ok := f.borrowOf(call, a); ok {
			f.writeBack(b, r+proj(nres+k, total), ind)
			continue
		}
		if id, ok := ast.Unparen(a).(*ast.Ident); ok {
			f.line(ind, fmt.Sprintf("%s := %s%s", f.ident(id), r, proj(nres+k, total)))
		}
	}
	if as == nil {
		return
	}
	for i, l := range as.Lhs {
		if i >= nres {
			break
		}
		v := r + proj(i, total)
		id, isID := l.(*ast.Ident)
		switch {
		case isID && id.Name == "_":
		case as.Tok == token.DEFINE && isID && t.info.Defs[id] != nil:
			f.let(t.info.Defs[id], l, v, ind)
		default:
			f.assign(l, v, ind)
		}
	}
}

// aliasCall: a call of a standard library function whose result
// shares memory with a slice argument in Go (bytes.TrimSpace). The
// model gives a copy, as for a slice expression.
func (t *translator) aliasCall(e ast.Expr) (string, bool) {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return "", false
	}
	if t.flagSetMethod(c, "Args") {
		return "flag.FlagSet.Args", true
	}
	if op := t.stateOpOf(c); op != nil {
		// b.Bytes() shares memory with the buffer.
		if op.typ == "Buffer" && (op.method == "Bytes" || op.method == "Next") {
			return "bytes.Buffer." + op.method, true
		}
		return "", false
	}
	fn := t.callee(c)
	if fn == nil {
		return "", false
	}
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil && fn.Name() == "SubexpNames" && isRegexpType(recv.Type()) {
		return "regexp.Regexp.SubexpNames", true
	}
	if recv := fn.Type().(*types.Signature).Recv(); recv != nil && isRegexpType(recv.Type()) && regexpByteViews[fn.Name()] {
		// Find, FindAll, FindSubmatch and FindAllSubmatch return views of
		// the input slice (#545): the model gives copies.
		return "regexp.Regexp." + fn.Name(), true
	}
	m, ok := t.stdModel(fn)
	if !ok || !m.alias {
		return "", false
	}
	return fn.Pkg().Path() + "." + fn.Name(), true
}

// checkAliasing rejects code where two slices or two pointers can share
// memory and a write through one can be seen through the other, because the
// model treats a slice and a pointer as a value with one owner.
//
// Slices: no copy of a slice variable, no slice expression, no return of a
// slice parameter, and not the same slice two times in a call.
//
// Pointers: a function that writes through a pointer has no copy of a
// pointer, other than a move such as l.head = &Node{Next: l.head}. A function
// that only reads can copy pointers, for example to walk a list. A function
// returns only a new pointer: &T{…}, new(T), nil, the result of a call, or a
// local variable that holds only such values.
func (f *funcCtx) checkAliasing() {
	t := f.t
	// A map variable is the same as a slice variable: a copy shares the map.
	isSliceVar := func(e ast.Expr) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return false
		}
		v, ok := t.info.Uses[id].(*types.Var)
		if !ok {
			return false
		}
		switch v.Type().Underlying().(type) {
		case *types.Slice, *types.Map:
			return true
		}
		return false
	}
	isPtr := t.isPointerExpr
	fresh, freshAt := f.fresh, f.freshAt
	writes := f.writesPointer()
	writesSlice, writesArray := f.writesSliceOrArrayMem()

	aliasCall := t.aliasCall
	// returned: the calls of b.Bytes() that a return gives, where b is a
	// local buffer that nothing else can write after the return.
	returned := map[*ast.CallExpr]bool{}
	// views: the local slice variables that can share memory with a slice
	// argument: they hold a slice expression on a slice, the result of an
	// alias call, an element of such a value, or another view.
	views := map[types.Object]bool{}
	var isView func(e ast.Expr) bool
	isView = func(e ast.Expr) bool {
		switch x := ast.Unparen(e).(type) {
		case *ast.SliceExpr:
			return !isString(t.info.Types[x.X].Type)
		case *ast.CallExpr:
			_, ok := aliasCall(x)
			return ok
		case *ast.IndexExpr:
			return isView(x.X)
		case *ast.Ident:
			return views[t.info.Uses[x]]
		}
		return false
	}
	isSliceType := func(e ast.Expr) bool {
		tv, ok := t.info.Types[e]
		if !ok || tv.Type == nil {
			return false
		}
		_, ok = tv.Type.Underlying().(*types.Slice)
		return ok
	}
	for changed := true; changed; {
		changed = false
		mark := func(id ast.Expr) {
			i, ok := id.(*ast.Ident)
			if !ok {
				return
			}
			o := t.info.Defs[i]
			if o == nil {
				o = t.info.Uses[i]
			}
			if o == nil || views[o] {
				return
			}
			if _, ok := o.Type().Underlying().(*types.Slice); !ok {
				return
			}
			views[o] = true
			changed = true
		}
		ast.Inspect(f.fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.AssignStmt:
				if len(n.Lhs) == len(n.Rhs) {
					for i, r := range n.Rhs {
						if isView(r) {
							mark(n.Lhs[i])
						}
					}
				} else if len(n.Rhs) == 1 && isView(n.Rhs[0]) {
					// b, a, ok := bytes.Cut(s, sep): each slice result
					// shares memory with s.
					for _, l := range n.Lhs {
						mark(l)
					}
				}
			case *ast.ValueSpec:
				for i, r := range n.Values {
					if isView(r) && i < len(n.Names) {
						mark(n.Names[i])
					}
				}
			case *ast.RangeStmt:
				if n.Value != nil && isView(n.X) {
					mark(n.Value)
				}
			}
			return true
		})
	}

	var checkLit func(lit ast.Expr, moved ast.Expr)
	checkLit = func(lit ast.Expr, moved ast.Expr) {
		at := f.stmtOf(lit)
		u, ok := ast.Unparen(lit).(*ast.UnaryExpr)
		var cl *ast.CompositeLit
		if ok && u.Op == token.AND {
			cl, _ = ast.Unparen(u.X).(*ast.CompositeLit)
		} else {
			cl, _ = ast.Unparen(lit).(*ast.CompositeLit)
		}
		if cl == nil {
			return
		}
		for _, e := range cl.Elts {
			if kv, ok := e.(*ast.KeyValueExpr); ok {
				e = kv.Value
			}
			// A literal in the literal holds copies too (issue #87).
			checkLit(e, nil)
			// A move or a copy that is not written (issue #87):
			// localCopies, sharedCopies and checkStores follow the copy.
			if isSliceVar(e) {
				if rule := f.ruleOfSliceCopy(e, nil, at); !copyOK(rule) {
					t.unsupportedShared(e, "a slice in a struct or a slice shares its memory", rule)
				}
			} else if isView(e) && isSliceType(e) {
				if rule := f.ruleOfKeptView(f.viewRoot(e), at); !copyOK(rule) || !f.localView(e) {
					t.unsupportedShared(e, "a slice in a struct or a slice shares its memory", rule)
				}
			}
			if writes && isPtr(e) && !freshAt(e, at) &&
				(moved == nil || !t.sameValue(e, moved)) {
				t.unsupportedShared(e, "a copy of a pointer in a function that writes through a pointer", f.ruleOfPtrCopy(e, nil, at))
			}
		}
	}

	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			if t.aliasChecks[n] {
				return false // _ = a[i:j] where an alias was: it copies nothing
			}
			for i, r := range n.Rhs {
				var lhs ast.Expr
				if len(n.Lhs) == len(n.Rhs) {
					lhs = n.Lhs[i]
				}
				if isSliceVar(r) {
					if rule := f.ruleOfSliceCopy(r, lhs, n); !copyOK(rule) {
						t.unsupportedShared(r, "a copy of a slice or map shares its memory", rule)
					}
				}
				if len(n.Lhs) == len(n.Rhs) && isView(r) && isSliceType(r) {
					if _, ok := ast.Unparen(n.Lhs[i]).(*ast.Ident); !ok {
						rule := f.ruleOfKeptView(f.viewRoot(r), n)
						if se, ok := ast.Unparen(r).(*ast.SliceExpr); ok && types.ExprString(ast.Unparen(se.X)) == types.ExprString(ast.Unparen(n.Lhs[i])) && !hasCall(t.info, se.X) {
							rule = RuleMove // s.items = s.items[1:]
						}
						if rule != RuleMove || !f.localView(r) {
							t.unsupportedShared(r, "a slice that shares memory with an argument, stored in a struct, a slice or a map", rule)
						}
					}
				}
				// A move such as l.head = l.head.Next: the old value of the
				// target has no owner after the assignment.
				move := len(n.Lhs) == len(n.Rhs) &&
					strings.HasPrefix(types.ExprString(r), types.ExprString(n.Lhs[i])+".")
				if writes && isPtr(r) && !freshAt(r, n) && !move {
					t.unsupportedShared(r, "a copy of a pointer in a function that writes through a pointer", f.ruleOfPtrCopy(r, lhs, n))
				}
				var moved ast.Expr
				if len(n.Lhs) == len(n.Rhs) {
					moved = n.Lhs[i]
				}
				checkLit(r, moved)
			}
			return true
		case *ast.ValueSpec:
			for i, r := range n.Values {
				var lhs ast.Expr
				if i < len(n.Names) {
					lhs = n.Names[i]
				}
				if isSliceVar(r) {
					if rule := f.ruleOfSliceCopy(r, lhs, n); !copyOK(rule) {
						t.unsupportedShared(r, "a copy of a slice or map shares its memory", rule)
					}
				}
				if writes && isPtr(r) && !freshAt(r, n) {
					t.unsupportedShared(r, "a copy of a pointer in a function that writes through a pointer", f.ruleOfPtrCopy(r, lhs, n))
				}
				checkLit(r, nil)
			}
		case *ast.ReturnStmt:
			for _, r := range n.Results {
				// A return of a part of a local that holds new memory is a
				// move (issue #87): the caller knows what the result
				// shares (findResShares).
				if se, ok := ast.Unparen(r).(*ast.SliceExpr); ok && !isString(t.info.Types[se.X].Type) {
					if f.ownedArrayReturn(se) {
						// A full slice of an owned value array is new storage
						// for the caller and has no spare capacity.
					} else if f.paramView(se) {
						// A part of a parameter (issue #88): the callers
						// know that the result shares its memory.
					} else if rule := f.ruleOfReturned(f.rootVar(se.X)); rule != RuleMove || !f.localView(se) || !isIdent(se.X) || !f.ownsMemory(f.rootVar(se.X)) {
						t.unsupportedShared(r, "return of a slice expression shares memory with the caller", rule)
					}
				} else if name, ok := aliasCall(r); ok && f.localBytes(r) {
					returned[ast.Unparen(r).(*ast.CallExpr)] = true
				} else if ok {
					t.unsupportedShared(r, "return of the result of "+name+" shares memory with the caller (return a copy)", f.ruleOfReturned(f.viewRoot(r)))
				} else if isView(r) && isSliceType(r) {
					if rule := f.ruleOfReturned(f.viewRoot(r)); rule != RuleMove || !isIdent(r) || !f.localView(r) || !f.ownsMemory(f.rootVar(r)) {
						t.unsupportedShared(r, "return of a slice that shares memory with an argument (a slice expression or a subslice) shares memory with the caller", rule)
					}
				}
				if isSliceVar(r) && t.info.Uses[ast.Unparen(r).(*ast.Ident)] != f.appendParam() && !f.placeResult(r) {
					if _, isParam := f.paramNames[t.info.Uses[ast.Unparen(r).(*ast.Ident)]]; isParam {
						t.unsupportedShared(r, "return of a slice or map parameter shares memory with the caller", RuleSummary)
					}
				}
				if isPtr(r) && !fresh(r) && !f.placeResult(r) {
					t.unsupportedShared(r, "return of a pointer that is not new shares memory with the caller", f.ruleOfPtrReturn(r))
				}
				checkLit(r, nil)
			}
		case *ast.SliceExpr:
			// A part of a slice that a call writes is a borrow (issue #85):
			// checkBorrows checks it.
			base := t.typeOf(n.X).Underlying()
			if ptr, ok := base.(*types.Pointer); ok {
				base = ptr.Elem().Underlying()
			}
			_, array := base.(*types.Array)
			if !isString(base) && (writesSlice || writesArray && array) && !f.isInoutArg(n) && !f.consumedView(n) && !f.returnedPart(n) && !f.paramView(n) && !f.ownedArrayReturn(n) {
				// A move such as a = a[1:] (issue #87): sharedCopies
				// and checkStores follow it.
				if rule := f.ruleOfView(n, n.X); rule != RuleMove || !f.localView(n) {
					t.unsupportedShared(n, "a slice expression in a function that writes a slice (the copy and the slice share memory)", rule)
				}
			}
		case *ast.CallExpr:
			f.checkFuncResult(n)
			if name, ok := aliasCall(n); ok && writesSlice && !returned[n] {
				t.unsupportedShared(n, "a call of "+name+" in a function that writes a slice (its result shares memory with its argument)", f.ruleOfView(n, f.aliasArg(n)))
			}
			// A bytes model writes no argument, so it can take the same
			// slice two times, as in bytes.Equal(a, a).
			if fn := t.callee(n); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == "bytes" {
				if _, ok := t.stdModel(fn); ok {
					return true
				}
			}
			// append(a, b...) writes no argument, and copies the
			// elements of b: b can be a (issue #94).
			if t.isBuiltinAppend(n) && n.Ellipsis.IsValid() {
				for _, a := range n.Args {
					checkLit(a, nil)
				}
				return true
			}
			// A call of a function whose writes are known: no two
			// arguments overlap where one is written (issue #85).
			if t.calledFunc(n) != nil || t.stateWrite(n) != nil {
				f.checkOverlap(n)
				for _, a := range n.Args {
					checkLit(a, nil)
				}
				return true
			}
			seen := map[types.Object]bool{}
			for _, a := range n.Args {
				if isSliceVar(a) || (isPtr(a) && !fresh(a)) {
					id, ok := ast.Unparen(a).(*ast.Ident)
					if !ok {
						continue
					}
					o := t.info.Uses[id]
					if seen[o] {
						t.unsupportedShared(a, "the same slice or pointer two times in one call", f.ruleOfSameArg(n, o))
					}
					seen[o] = true
				}
				checkLit(a, nil)
			}
		}
		return true
	})
}

func (f *funcCtx) returnStmt(s *ast.ReturnStmt, ind int) {
	if f.loops > 0 && f.retVar != "" {
		f.inLoopReturn = true
		defer func() { f.inLoopReturn = false }()
	}
	f.hoistAcquire(ind, nil, s.Results...)
	f.hoistInout(ind, onlyCall(s.Results), nil, s.Results...)
	if len(s.Results) == 1 {
		f.hoistAs(s.Results[0], ind)
		f.hoistScan(s.Results[0], ind)
	}
	// return g(p, …) where g writes p: the call and its write-back first,
	// then the return of its results.
	var override []string
	if len(s.Results) == 1 {
		if call, ok := ast.Unparen(s.Results[0]).(*ast.CallExpr); ok && len(f.t.inoutArgs(call)) > 0 {
			nres := f.t.resultCount(call)
			if nres != f.sig.Results().Len() {
				f.t.unsupported(s, "this return")
				return
			}
			total := nres + len(f.t.inoutArgs(call))
			f.callWithWriteBack(call, nil, ind)
			override = make([]string, nres)
			last := f.lastCallResult
			for k := range override {
				override[k] = last + proj(k, total)
			}
		}
	}
	resVal := func(i int, r ast.Expr) string {
		if override != nil {
			return override[i]
		}
		return f.valueAs(r, f.sig.Results().At(i).Type())
	}
	if override != nil {
		s = &ast.ReturnStmt{Return: s.Return, Results: make([]ast.Expr, len(override))}
		for k := range s.Results {
			s.Results[k] = &ast.BadExpr{}
		}
	}
	if len(f.deferred) > 0 {
		// Go evaluates the results, then runs the deferred calls.
		if len(s.Results) == 1 && f.sig.Results().Len() > 1 {
			f.t.unsupported(s, "return f() in a function with defer")
			return
		}
		var vals []string
		for i, r := range s.Results {
			tn := f.tmp("rv")
			ty := f.t.leanType(f.sig.Results().At(i).Type(), s)
			f.line(ind, fmt.Sprintf("let %s : %s := %s", tn, ty, strip(resVal(i, r))))
			vals = append(vals, tn)
		}
		if len(s.Results) == 0 && len(f.results) > 0 {
			vals = append(vals, f.resultNames...)
		}
		f.runDeferred(ind)
		all := append(vals, f.inoutValues()...)
		if len(all) == 0 {
			f.line(ind, "return ()")
		} else {
			f.line(ind, "return "+tuple(all))
		}
		return
	}
	if len(f.inout) > 0 {
		var vals []string
		switch {
		case len(s.Results) == 0:
			vals = append(vals, f.resultNames[:len(f.results)]...)
		case len(s.Results) == 1 && f.sig.Results().Len() > 1:
			f.t.unsupported(s, "return f() in a function that writes a slice parameter")
			return
		default:
			for i, r := range s.Results {
				vals = append(vals, resVal(i, r))
			}
		}
		f.line(ind, "return "+tuple(append(vals, f.inoutValues()...)))
		return
	}
	switch {
	case len(s.Results) == 0 && len(f.results) > 0:
		f.line(ind, "return "+tuple(f.resultNames))
	case len(s.Results) == 0:
		f.line(ind, "return ()")
	case override == nil && len(s.Results) == 1 && f.sig.Results().Len() > 1:
		call, ok := ast.Unparen(s.Results[0]).(*ast.CallExpr)
		if !ok {
			f.t.unsupported(s, "this return")
			return
		}
		f.line(ind, "return (← "+f.callTerm(call)+")")
	default:
		vals := make([]string, len(s.Results))
		for i, r := range s.Results {
			vals[i] = resVal(i, r)
		}
		if len(vals) == 1 {
			vals[0] = strip(vals[0])
		}
		f.line(ind, "return "+tuple(vals))
	}
}

func (f *funcCtx) ifStmt(s *ast.IfStmt, ind int) {
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	f.hoistAcquire(ind, nil, s.Cond)
	cond, inout := f.ifInOutCond(s.Cond, ind)
	if !inout {
		f.hoistInout(ind, nil, nil, s.Cond)
		f.hoistAs(s.Cond, ind)
		f.hoistScan(s.Cond, ind)
		cond = f.cond(s.Cond)
	}
	f.line(ind, "if "+cond+" then")
	f.block(s.Body.List, ind+1)
	switch e := s.Else.(type) {
	case nil:
	case *ast.BlockStmt:
		f.line(ind, "else")
		f.block(e.List, ind+1)
	case *ast.IfStmt:
		f.line(ind, "else")
		f.ifStmt(e, ind+1)
	}
}

// ifInOutCond writes back the arguments of a standalone boolean call before
// either branch reads them. A matched call skips the library As and Scan hoists.
func (f *funcCtx) ifInOutCond(e ast.Expr, ind int) (string, bool) {
	x := ast.Unparen(e)
	negated := false
	if unary, ok := x.(*ast.UnaryExpr); ok && unary.Op == token.NOT {
		x = ast.Unparen(unary.X)
		negated = true
	}
	call, ok := x.(*ast.CallExpr)
	if !ok || f.lit != nil {
		return "", false
	}
	t := f.t
	fn := t.calledFunc(call)
	if fn == nil || fn.Pkg() != t.pkg || t.rec[fn.Origin()] != nil || !types.Identical(t.typeOf(call).Underlying(), types.Typ[types.Bool]) {
		return "", false
	}
	args := t.inoutArgs(call)
	if len(args) == 0 {
		return "", false
	}
	f.curInd = ind
	f.callWithWriteBack(call, nil, ind)
	result := f.lastCallResult + proj(0, 1+len(args))
	if negated {
		result = "!" + result
	}
	return result, true
}

// cond translates a condition of an if, a for or a switch case.
func (f *funcCtx) cond(e ast.Expr) string {
	return strip(f.expr(e).s)
}

func (f *funcCtx) forStmt(s *ast.ForStmt, ind int) {
	if s.Cond != nil {
		if c := f.t.scanCallIn(s.Cond); c != nil && ast.Unparen(s.Cond) == ast.Expr(c) {
			f.scanLoop(s, c, ind)
			return
		}
	}
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	if s.Post != nil {
		ast.Inspect(s.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.FuncLit, *ast.ForStmt, *ast.RangeStmt:
				return false
			case *ast.BranchStmt:
				if n.Tok == token.CONTINUE {
					f.t.unsupported(n, "continue in a for loop with a post statement")
				}
			}
			return true
		})
	}
	cond, exitCond := "true", "true"
	if s.Cond != nil {
		cond = f.cond(s.Cond)
		// A condition with a call, a slice expression or a comparison that is
		// an input is evaluated in the body (checkInBody), and the invariant
		// cannot repeat it.
		impure := hasCall(f.t.info, s.Cond)
		ast.Inspect(s.Cond, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.SliceExpr:
				impure = true
			case *ast.BinaryExpr:
				impure = impure || f.t.nilInput(n)
			}
			return !impure
		})
		if impure {
			exitCond = ""
		} else {
			f.pure = true
			exitCond = f.cond(s.Cond)
			f.pure = false
		}
	}
	// If the condition divides by a variable, it can panic, so it has
	// (← goDiv …), which cannot be in the while condition or in the
	// invariant. The loop becomes while true … do if ¬ cond then break.
	// The invariant uses plain division: the loop exits only after the
	// condition was evaluated without a panic, so the divisor is not zero.
	checkInBody := strings.Contains(cond, "(←")
	f.loopInd = ind
	invs, dec := f.loopContracts(s, s.Body.Lbrace, false)
	hasExit := loopHasExit(s, s.Body)
	if !hasExit && exitCond != "" {
		// When the loop ends, the condition is false.
		invs = append(invs, fmt.Sprintf("(done → ¬ %s)", atom(exitCond)))
	}
	invs = append(invs, f.retInvariants(s, s.Body, exitCond)...)
	invs = append(f.heapLoopFrame(ind, s.Cond, s.Post, s.Body), invs...)
	invs = append(invs, f.deferInvariant(s)...)
	inv := "True"
	if len(invs) > 0 {
		inv = strings.Join(invs, " ∧\n"+strings.Repeat("  ", ind+3))
	}
	if checkInBody {
		f.line(ind, "while true")
	} else {
		f.line(ind, "while "+cond)
	}
	f.line(ind+1, f.invariantHead())
	f.line(ind+2, inv)
	f.line(ind+1, f.decreasing(dec))
	f.line(ind, "do")
	f.loops++
	saved := f.switches
	f.switches = 0
	if checkInBody {
		f.line(ind+1, "if ¬ "+atom(cond)+" then")
		f.line(ind+2, "break")
	}
	f.block(s.Body.List, ind+1)
	if s.Post != nil {
		f.stmt(s.Post, ind+1)
	}
	f.switches = saved
	f.loops--
	f.afterLoop(s.Body, ind)
}

func (f *funcCtx) switchStmt(s *ast.SwitchStmt, ind int) {
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	tag := ""
	if s.Tag != nil {
		f.checkReflectSwitch(s)
		f.hoistAcquire(ind, nil, s.Tag)
		f.hoistInout(ind, nil, nil, s.Tag)
		tag = f.value(s.Tag)
		if hasCall(f.t.info, s.Tag) || strings.ContainsAny(tag, " (") {
			tn := f.tmp("tag")
			f.line(ind, fmt.Sprintf("let %s := %s", tn, tag))
			tag = tn
		}
	}
	var def *ast.CaseClause
	var cases []*ast.CaseClause
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		for _, st := range cc.Body {
			if b, ok := st.(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				f.t.unsupported(b, "fallthrough")
			}
		}
		if cc.List == nil {
			def = cc
			continue
		}
		cases = append(cases, cc)
	}
	f.switches++
	for i, cc := range cases {
		kw := "if"
		if i > 0 {
			kw = "else if"
		}
		f.line(ind, kw+" "+f.caseCond(cc, tag)+" then")
		f.block(cc.Body, ind+1)
	}
	if def != nil {
		if len(cases) == 0 {
			f.block(def.Body, ind)
		} else {
			f.line(ind, "else")
			f.block(def.Body, ind+1)
		}
	}
	f.switches--
}

// caseCond translates the expressions of a case clause to one condition.
// Go evaluates them from left to right and stops at the first one that
// matches (issue #68). Lean lifts each (← …) of a condition to before the
// condition, but not to before the if of an earlier case: else if is a
// branch of its own. So a case with one expression, and a case with no
// action in its expressions after the first, is a plain condition, and
// the other cases test each expression after the first in a branch of
// its own, as || does.
func (f *funcCtx) caseCond(cc *ast.CaseClause, tag string) string {
	var conds []val
	for _, e := range cc.List {
		if isNil(f.t.info, e) {
			conds = append(conds, val{s: f.t.unsupportedFix(e, "case nil in a switch", "case nil in a switch", "Write if x == nil { … } in place of the case.")})
			continue
		}
		if tag != "" {
			conds = append(conds, val{s: fmt.Sprintf("%s = %s", tag, atom(f.value(e))), prop: true})
		} else {
			conds = append(conds, f.expr(e))
		}
	}
	if len(conds) == 1 {
		return strip(conds[0].s)
	}
	lifted := false
	for _, c := range conds[1:] {
		lifted = lifted || strings.Contains(c.s, "(←")
	}
	if !lifted {
		parts := make([]string, len(conds))
		for i, c := range conds {
			parts[i] = atom(c.s)
		}
		return strings.Join(parts, " ∨ ")
	}
	// c₁ ∨ c₂ ∨ c₃ is c₁ || (c₂ || c₃), with c₂ || c₃ in the else
	// branch of c₁.
	rest := conds[len(conds)-1]
	for i := len(conds) - 2; i >= 0; i-- {
		ys := rest.s
		if rest.prop {
			ys = "decide " + atom(ys)
		}
		rest = val{s: fmt.Sprintf("(← if %s then pure true else (do return %s))", strip(conds[i].s), ys)}
	}
	return strip(rest.s)
}

// terminates tells if a list of statements ends with a terminating statement
// (Go specification, "Terminating statements") that Lean accepts as the end
// of a function: a return, a panic, or an if or switch where each branch ends
// so. An infinite for loop is not one.
func terminates(list []ast.Stmt) bool {
	if len(list) == 0 {
		return false
	}
	switch s := list[len(list)-1].(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.ExprStmt:
		if c, ok := ast.Unparen(s.X).(*ast.CallExpr); ok {
			if id, ok := c.Fun.(*ast.Ident); ok && id.Name == "panic" {
				return true
			}
		}
	case *ast.BlockStmt:
		return terminates(s.List)
	case *ast.IfStmt:
		if s.Else == nil || !terminates(s.Body.List) {
			return false
		}
		return terminates([]ast.Stmt{s.Else})
	case *ast.SwitchStmt:
		return switchTerminates(s.Body)
	case *ast.TypeSwitchStmt:
		return switchTerminates(s.Body)
	}
	return false
}

// switchTerminates tells if a switch has a default and each case ends so.
func switchTerminates(body *ast.BlockStmt) bool {
	hasDefault := false
	for _, c := range body.List {
		cc := c.(*ast.CaseClause)
		if cc.List == nil {
			hasDefault = true
		}
		if !terminates(cc.Body) {
			return false
		}
	}
	return hasDefault
}

// hasCall tells if an expression has a function call. A conversion and the
// built-ins len, min and max are not calls: they have no effects.
func hasCall(info *types.Info, e ast.Expr) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || info.Types[c.Fun].IsType() {
			return !found
		}
		if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
			if b, ok := info.Uses[id].(*types.Builtin); ok {
				switch b.Name() {
				case "len", "min", "max":
					return true
				}
			}
		}
		found = true
		return false
	})
	return found
}

// proj gives the Lean projection of element i of an n-tuple.
func proj(i, n int) string {
	if n == 1 {
		return ""
	}
	s := ""
	for j := 0; j < i; j++ {
		s += ".2"
	}
	if i < n-1 {
		s += ".1"
	}
	return s
}

func tuple(vals []string) string {
	if len(vals) == 1 {
		return vals[0]
	}
	return "(" + strings.Join(vals, ", ") + ")"
}

func conj(parts []string) string {
	if len(parts) == 0 {
		return "True"
	}
	if len(parts) == 1 {
		return strip(parts[0])
	}
	ps := make([]string, len(parts))
	for i, p := range parts {
		ps[i] = atom(p)
	}
	return strings.Join(ps, " ∧ ")
}

// atom puts parentheses around a term if it has a space and is not already
// in parentheses.
// strip removes the outer parentheses of a term, if they enclose all of it.
// It keeps the parentheses of a type ascription (x : T) and of a nested
// action (← x).
func strip(s string) string {
	for strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") && balanced(s[1:len(s)-1]) &&
		!strings.HasPrefix(s, "(←") && !hasTopLevelColon(s[1:len(s)-1]) {
		s = s[1 : len(s)-1]
	}
	return s
}

// hasTopLevelColon tells if s has " : " outside parentheses and braces.
func hasTopLevelColon(s string) bool {
	d := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '{', '[':
			d++
		case ')', '}', ']':
			d--
		case ':':
			if d == 0 && i > 0 && s[i-1] == ' ' && i+1 < len(s) && s[i+1] == ' ' {
				return true
			}
		}
	}
	return false
}

func atom(s string) string {
	// A negative literal has no space, but `some -1` is `some - 1` in Lean
	// (issue #739): a leading minus is never an atom.
	if !strings.ContainsAny(s, " \n") && !strings.HasPrefix(s, "-") {
		return s
	}
	if strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") && balanced(s[1:len(s)-1]) {
		return s
	}
	return "(" + s + ")"
}

func balanced(s string) bool {
	d := 0
	for _, r := range s {
		switch r {
		case '(':
			d++
		case ')':
			d--
			if d < 0 {
				return false
			}
		}
	}
	return d == 0
}

// rangeStmt translates a range loop over a slice, an array or an integer
// into a while loop with a counter:
//
//	let n := a.len
//	let mut i : Int64 := 0
//	while i < n invariant … decreasing (n - i) do
//	  let v ← a.get i
//	  let i₁ := i      -- the index in this iteration
//	  i := i + 1
//	  body
//
// In //lean:invariant, the index variable is the counter: the number of
// iterations that are done. The translator adds 0 ≤ i ≤ n and, for a slice,
// len(a) == n. //lean:decreases is not necessary.
func (f *funcCtx) rangeStmt(s *ast.RangeStmt, ind int) {
	t := f.t
	if s.Tok == token.ASSIGN {
		t.unsupported(s, "range with = (use :=)")
		f.insideRange(s, ind)
		return
	}
	xt := t.info.Types[s.X].Type
	var src, n string
	backward := t.backwardRanges[s]
	var elem types.Type
	pairs := false // the source is a slice of (key, value) pairs
	switch u := xt.Underlying().(type) {
	case *types.Slice, *types.Array:
		if hasCall(t.info, s.X) && rangeCallOf(t, s.X) == nil {
			t.unsupported(s.X, "range over an expression with a call that is not the result of a call, or a part of it")
			f.insideRange(s, ind)
			return
		}
		// Go evaluates the range expression one time. The model reads the
		// elements of a slice variable from the variable at each pass, as
		// Go reads them from its memory, so the body must not give the
		// variable a new value. Go copies an array before the loop, and
		// the model reads the elements of an array, and of any other
		// expression, from a copy of its value before the loop. The checks
		// of copies that share memory (checkRanges) reject the writes in
		// the body to the memory that the copy shares: the elements of a
		// slice, and the memory that a pointer in the elements points to
		// (issue #131). The result of a call (issue #68) is a value of its
		// own in the model: if it can share memory with an argument, the
		// body must not write that memory (checkRanges too).
		_, isArray := u.(*types.Array)
		isVar := false
		if id, ok := ast.Unparen(s.X).(*ast.Ident); ok && !isArray {
			isVar = true
			obj := t.info.Uses[id]
			ast.Inspect(s.Body, func(nd ast.Node) bool {
				check := func(l ast.Expr) {
					if lid, ok := ast.Unparen(l).(*ast.Ident); ok && t.info.Uses[lid] == obj {
						t.unsupported(l, "a change of the slice of a range loop in its body")
					}
				}
				switch as := nd.(type) {
				case *ast.AssignStmt:
					for _, l := range as.Lhs {
						check(l)
					}
				case *ast.IncDecStmt:
					check(as.X)
				case *ast.UnaryExpr:
					// &a lets a call give the variable a new value.
					if as.Op == token.AND {
						check(as.X)
					}
				}
				return true
			})
		}
		if isVar {
			src = f.ident(ast.Unparen(s.X).(*ast.Ident))
		} else {
			src = f.tmp("xs")
			f.line(ind, fmt.Sprintf("let %s := %s", src, strip(f.value(s.X))))
		}
		n = f.tmp("n")
		f.line(ind, fmt.Sprintf("let %s := %s.len", n, src))
		if sl, ok := u.(*types.Slice); ok {
			elem = sl.Elem()
		} else {
			elem = u.(*types.Array).Elem()
		}
	case *types.Basic:
		if isString(xt) {
			// for i, r := range s: the byte index and the rune.
			src = f.rangePairs(s, "runeSlice", ind)
			if src == "" {
				return
			}
			pairs = true
			n = f.tmp("n")
			f.line(ind, fmt.Sprintf("let %s := %s.len", n, src))
			break
		}
		if !isSigned(xt) {
			t.unsupported(s.X, "range over this type")
			f.insideRange(s, ind)
			return
		}
		n = f.tmp("n")
		f.line(ind, fmt.Sprintf("let %s : %s := %s", n, t.leanType(xt, s), strip(f.value(s.X))))
	case *types.Map:
		// for k, v := range m: the entries in an order that the proof does
		// not know (GoMap.order), so the proof holds for each order.
		src = f.rangePairs(s, "orderSlice", ind)
		if src == "" {
			return
		}
		pairs = true
		n = f.tmp("n")
		f.line(ind, fmt.Sprintf("let %s := %s.len", n, src))
	case *types.Signature:
		// Go 1.23 calls the function with the body as yield (issue #68).
		// The body would be a Lean function that changes the variables
		// around it, and a function value of the model cannot.
		t.unsupported(s.X, "range over a function (iter.Seq, iter.Seq2): the body of the loop is a yield function that changes the variables around it, and a function value of the model cannot (PLAN.md 8.54)")
		f.insideRange(s, ind)
		return
	default:
		t.unsupported(s.X, "range over "+types.TypeString(xt, t.qualifier))
		f.insideRange(s, ind)
		return
	}

	var keyObj, valObj types.Object
	if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
		keyObj = t.info.Defs[id]
	}
	if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
		valObj = t.info.Defs[id]
	}
	cty := "Int64"
	if src == "" {
		cty = t.leanType(xt, s)
	}
	var counter string
	if keyObj != nil && !pairs && !backward {
		counter = f.declare(keyObj, keyObj.Name(), 0)
	} else {
		counter = f.tmp("i")
	}
	f.line(ind, fmt.Sprintf("let mut %s : %s := 0", counter, cty))

	f.rangeCounter = counter
	f.loopInd = ind
	invs, dec := f.loopContracts(s, s.Body.Lbrace, true)
	f.rangeCounter = ""
	auto := []string{fmt.Sprintf("(0 ≤ %s.toInt ∧ %s.toInt ≤ %s.toInt)", counter, counter, n)}
	if src != "" {
		auto = append(auto, fmt.Sprintf("((%s.size : Int) = %s.toInt)", src, n))
	}
	invs = append(auto, invs...)
	if !loopHasExit(s, s.Body) {
		invs = append(invs, fmt.Sprintf("(done → ¬ %s < %s)", counter, n))
	}
	invs = append(invs, f.retInvariants(s, s.Body, fmt.Sprintf("%s < %s", counter, n))...)
	if dec == "" {
		dec = fmt.Sprintf("(%s.toInt - %s.toInt).toNat", n, counter)
	}
	invs = append(f.heapLoopFrame(ind, s.Body), invs...)
	invs = append(invs, f.deferInvariant(s)...)
	f.line(ind, fmt.Sprintf("while %s < %s", counter, n))
	f.line(ind+1, f.invariantHead())
	f.line(ind+2, strings.Join(invs, " ∧\n"+strings.Repeat("  ", ind+3)))
	f.line(ind+1, f.decreasing(dec))
	f.line(ind, "do")
	f.loops++
	saved := f.switches
	f.switches = 0
	if pairs {
		if keyObj != nil || valObj != nil {
			e := f.tmp("e")
			f.line(ind+1, fmt.Sprintf("let %s ← %s.get %s", e, src, counter))
			if keyObj != nil {
				f.let(keyObj, s.Key, e+".1", ind+1)
			}
			if valObj != nil {
				f.let(valObj, s.Value, e+".2", ind+1)
			}
		}
	} else {
		index := counter
		if backward && (keyObj != nil || valObj != nil) {
			// The counter still measures completed iterations. The loop reads
			// the current element before the body, so writes to later elements
			// are visible on subsequent iterations.
			index = f.tmp("idx")
			f.line(ind+1, fmt.Sprintf("let %s := %s - 1 - %s", index, n, counter))
		}
		if valObj != nil {
			f.let(valObj, s.Value, fmt.Sprintf("(← %s.get %s)", src, index), ind+1)
		}
		if keyObj != nil {
			// The body sees the index of this iteration, in its own variable.
			cur := f.declare(keyObj, keyObj.Name(), 0)
			kw := "let"
			if f.mut[keyObj] {
				kw = "let mut"
			}
			f.line(ind+1, fmt.Sprintf("%s %s : %s := %s", kw, cur, cty, index))
		}
	}
	f.line(ind+1, fmt.Sprintf("%s := %s + 1", counter, counter))
	f.block(s.Body.List, ind+1)
	f.switches = saved
	f.loops--
	f.afterLoop(s.Body, ind)
	_ = elem
}

// rangePairs starts a range loop over a map or a string: it gives the name
// of a slice of pairs (fn is GoMap.orderSlice or GoString.runeSlice). The
// range expression is a variable that the body does not change, a call
// (issue #68), or another expression, which Go evaluates one time, before
// the loop. A string
// cannot change, and the body must not write the entries of the map, also
// by a call, or the memory that the call can share with an argument
// (checkRanges).
func (f *funcCtx) rangePairs(s *ast.RangeStmt, fn string, ind int) string {
	t := f.t
	if rangeCallOf(t, s.X) != nil {
		src := f.tmp("xs")
		f.line(ind, fmt.Sprintf("let %s := %s.%s", src, atom(f.value(s.X)), fn))
		return src
	}
	id, ok := ast.Unparen(s.X).(*ast.Ident)
	if !ok {
		// Another expression (a field e.Data, an element k[i], a part of a
		// string s[1:]): Go evaluates it one time, before the loop, and so
		// does the model. A string cannot change. A write of the entries
		// of a map in the body is an error (checkRanges); a write of the
		// place itself (e.Data = nil) is not, as Go goes on with the old map.
		src := f.tmp("xs")
		f.line(ind, fmt.Sprintf("let %s := %s.%s", src, atom(f.value(s.X)), fn))
		return src
	}
	obj := t.info.Uses[id]
	ast.Inspect(s.Body, func(nd ast.Node) bool {
		check := func(l ast.Expr) {
			if lr, _, _ := f.pathRoot(l); lr != nil && t.info.Uses[lr] == obj {
				// checkRanges can reject a write of an entry first.
				pos := t.fset.Position(l.Pos())
				for _, e := range t.errs {
					if e.Pos == pos {
						return
					}
				}
				t.unsupported(l, "a change of the map or string of a range loop in its body")
			}
		}
		switch x := nd.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				check(l)
			}
		case *ast.IncDecStmt:
			check(x.X)
		case *ast.CallExpr:
			if b, ok := ast.Unparen(x.Fun).(*ast.Ident); ok && b.Name == "delete" && len(x.Args) > 0 {
				check(x.Args[0])
			}
		}
		return true
	})
	src := f.tmp("xs")
	f.line(ind, fmt.Sprintf("let %s := %s.%s", src, f.ident(id), fn))
	return src
}

// rangeCallOf gives the call whose result the range expression e is
// (issue #68): f(x), a part of it (f(x)[i:j]), or a conversion of it; or
// nil.
func rangeCallOf(t *translator, e ast.Expr) *ast.CallExpr {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SliceExpr:
			e = x.X
		case *ast.CallExpr:
			if !t.info.Types[x.Fun].IsType() {
				return x
			}
			if len(x.Args) != 1 {
				return nil
			}
			e = x.Args[0]
		default:
			return nil
		}
	}
}

// retInvariants gives the invariants of a loop about the return variable:
// a value in it satisfies the contract, and if the loop ends with no return
// and has no break, its condition is false.
func (f *funcCtx) retInvariants(loop ast.Node, body *ast.BlockStmt, cond string) []string {
	if f.retVar == "" {
		return nil
	}
	var invs []string
	if f.retPost != "" {
		invs = append(invs, f.retPost)
	}
	if hasReturn(body) && !hasBreak(body) && cond != "" {
		invs = append(invs, fmt.Sprintf("(done → %s = none → ¬ %s)", f.retVar, atom(cond)))
	}
	return invs
}

// afterLoop ends a loop whose body can return: the function returns the
// value, or an outer loop ends too.
func (f *funcCtx) afterLoop(body *ast.BlockStmt, ind int) {
	if f.retVar == "" || !hasReturn(body) {
		return
	}
	if f.loops > 0 {
		f.line(ind, fmt.Sprintf("if %s.isSome then", f.retVar))
		f.line(ind+1, "break")
		return
	}
	// The pattern variable is a fresh name: a Go local named v is a mutable
	// variable of Lean, which a pattern cannot shadow (issue #736).
	rv := f.tmp("retv")
	f.line(ind, fmt.Sprintf("match %s with", f.retVar))
	f.line(ind, fmt.Sprintf("| some %s => return %s", rv, rv))
	f.line(ind, "| none => pure ()")
}

// hasReturn tells if a body has a return (not in a function literal).
func hasReturn(body ast.Node) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			found = true
		}
		return !found
	})
	return found
}

// hasBreak tells if a loop body has a break of that loop.
func hasBreak(body ast.Node) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit, *ast.ForStmt, *ast.RangeStmt:
			return false
		case *ast.BranchStmt:
			if n.Tok == token.BREAK {
				found = true
			}
		}
		return !found
	})
	return found
}

// returnInLoop tells if a function body has a return in a loop.
func returnInLoop(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt:
			found = found || hasReturn(n.Body)
		case *ast.RangeStmt:
			found = found || hasReturn(n.Body)
		}
		return !found
	})
	return found
}

// hasDefer tells if a function body has a defer statement.
func hasDefer(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if _, ok := n.(*ast.DeferStmt); ok {
			found = true
		}
		return !found
	})
	return found
}

// loopHasExit tells if a break or a return in the body of loop can end it.
// Then the loop can end with done = true while its condition is true.
func loopHasExit(loop ast.Node, body *ast.BlockStmt) bool {
	hasExit := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			// A break in a nested loop ends only that loop, but a return
			// in it ends this loop too.
			ast.Inspect(n, func(m ast.Node) bool {
				if _, ok := m.(*ast.ReturnStmt); ok {
					hasExit = true
				}
				return true
			})
			return false
		case *ast.BranchStmt:
			if n.Tok == token.BREAK {
				hasExit = true
			}
		case *ast.ReturnStmt:
			hasExit = true
		}
		return true
	})
	return hasExit
}

// typeSwitch translates `switch v := x.(type)` on an interface of the package
// to a match on its cases.
func (f *funcCtx) typeSwitch(s *ast.TypeSwitchStmt, ind int) {
	t := f.t
	if s.Init != nil {
		f.stmt(s.Init, ind)
	}
	var x ast.Expr
	switch a := s.Assign.(type) {
	case *ast.AssignStmt:
		x = a.Rhs[0].(*ast.TypeAssertExpr).X
	case *ast.ExprStmt:
		x = a.X.(*ast.TypeAssertExpr).X
	}
	if t.dynSubject(t.info.Types[x].Type) {
		f.dynTypeSwitch(s, x, t.info.Types[x].Type, ind)
		return
	}
	it := t.ifaceOf(t.info.Types[x].Type)
	if it == nil {
		t.unsupported(s, "a type switch on this type")
		return
	}
	f.line(ind, "match "+atom(f.value(x))+" with")
	hasDefault := false
	f.switches++
	for _, c := range s.Body.List {
		cc := c.(*ast.CaseClause)
		obj := t.info.Implicits[cc]
		bind := "_"
		if obj != nil {
			bind = f.declare(obj, obj.Name(), 0)
		}
		switch {
		case cc.List == nil:
			hasDefault = true
			f.line(ind, "| _ =>")
		case len(cc.List) != 1:
			t.unsupported(cc, "a type switch case with more than one type")
			continue
		case isNil(t.info, cc.List[0]):
			f.line(ind, "| .nil =>")
		default:
			named, ok := t.info.Types[cc.List[0]].Type.(*types.Named)
			if !ok {
				t.unsupported(cc, "this type switch case")
				continue
			}
			f.line(ind, fmt.Sprintf("| .%s %s =>", leanName(named.Obj().Name()), bind))
		}
		f.block(cc.Body, ind+1)
	}
	f.switches--
	if !hasDefault {
		f.line(ind, "| _ =>")
		f.line(ind+1, "pure ()")
	}
}

// localBytes tells if e is b.Bytes() where b is a local variable of the
// function that has the type bytes.Buffer (not a parameter, not a pointer):
// after a return no code can write b, so the slice is the only name for
// the bytes.
func (f *funcCtx) localBytes(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	op := f.t.stateOpOf(c)
	if op == nil || op.typ != "Buffer" || (op.method != "Bytes" && op.method != "Next") {
		return false
	}
	id, ok := ast.Unparen(op.recv).(*ast.Ident)
	if !ok {
		return false
	}
	obj, ok := f.t.info.Uses[id].(*types.Var)
	if !ok || obj.IsField() || obj.Parent() == f.t.pkg.Scope() {
		return false
	}
	if _, isParam := f.paramNames[obj]; isParam {
		return false
	}
	if !op.ptr {
		return true
	}
	// A pointer: only if it is new (b := &bytes.Buffer{}, new(bytes.Buffer))
	// and nothing assigns it again.
	fresh, others := 0, 0
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		if as, ok := n.(*ast.AssignStmt); ok {
			for i, l := range as.Lhs {
				if lid, ok := l.(*ast.Ident); ok && (f.t.info.Defs[lid] == obj || f.t.info.Uses[lid] == obj) {
					if as.Tok == token.DEFINE && len(as.Lhs) == len(as.Rhs) && isNewPtr(f.t.info, as.Rhs[i]) {
						fresh++
					} else {
						others++
					}
				}
			}
		}
		return true
	})
	return fresh == 1 && others == 0
}

// isNewPtr tells if e makes a new pointer: &T{…} or new(T).
func isNewPtr(info *types.Info, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.UnaryExpr:
		_, ok := ast.Unparen(x.X).(*ast.CompositeLit)
		return x.Op == token.AND && ok
	case *ast.CallExpr:
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			b, ok := info.Uses[id].(*types.Builtin)
			return ok && b.Name() == "new"
		}
	}
	return false
}

// resultCount gives the number of results of the function that a call calls.
func (t *translator) resultCount(call *ast.CallExpr) int {
	if isBuiltinCall(t.info, call, "copy") {
		return 1
	}
	if callee := t.calledFunc(call); callee != nil {
		return callee.Type().(*types.Signature).Results().Len()
	}
	if sig, ok := t.info.Types[call.Fun].Type.Underlying().(*types.Signature); ok {
		return sig.Results().Len() // a method of a buffer or a builder, or a function value
	}
	return 0
}

// checkNetInterfaceWrites rejects a write through a field of a net.Interface
// (issue #439): the table that net.Interfaces gives is a new value for each
// call, and the model has the fields as read-only values (Net.lean). A write to
// a field, or to an element of its HardwareAddr, or &i.Field, is an error.
func (f *funcCtx) checkNetInterfaceWrites() {
	t := f.t
	if f.fd == nil || f.fd.Body == nil {
		return
	}
	through := func(e ast.Expr) bool {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.SelectorExpr:
				if sel, ok := t.info.Selections[x]; ok && sel.Kind() == types.FieldVal {
					if isNetInterface(sel.Recv()) {
						return true
					}
				}
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.SliceExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			default:
				return false
			}
		}
	}
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		var target ast.Expr
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if through(l) {
					target = l
				}
			}
		case *ast.IncDecStmt:
			if through(n.X) {
				target = n.X
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND && through(n.X) {
				target = n.X
			}
		case *ast.CallExpr:
			for _, a := range t.inoutArgs(n) {
				if through(a) {
					target = a
				}
			}
		}
		if target != nil {
			t.unsupported(target, "a write through a field of a net.Interface (the model has the table that net.Interfaces gives as read-only values)")
		}
		return true
	})
}

// lhsType gives the type of the variable or the place that l, the left side
// of an assignment, names, or nil if it is not known. The left side of :=
// that names a variable that is not new has no type in info.Types.
func (t *translator) lhsType(l ast.Expr) types.Type {
	lt := t.info.Types[l].Type
	if id, ok := ast.Unparen(l).(*ast.Ident); ok && lt == nil {
		if obj := t.info.ObjectOf(id); obj != nil {
			lt = obj.Type()
		}
	}
	if lt == nil {
		return nil
	}
	return t.substType(lt)
}
