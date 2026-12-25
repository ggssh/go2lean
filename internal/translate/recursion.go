package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Recursive functions (issue #797). A function that calls itself, directly
// or through other functions of the package, needs a termination measure in
// its doc comment, as a for loop does:
//
//	//lean:requires n >= 0
//	//lean:decreases n
//	func Fact(n int) int {
//		if n == 0 {
//			return 1
//		}
//		return n * Fact(n-1)
//	}
//
// The model is a recursive Lean definition. Lean accepts it only if a
// measure gets smaller at each recursive call, and that can depend on the
// //lean:requires lines and on what the code did before the call, which a
// definition does not know. So each recursive call asks:
//
//	if rec_lt : Fact.measure a < Fact.measure n then Fact a else Fact.notDecreasing a
//
// The hypothesis rec_lt is the termination proof (decreasing_by exact
// rec_lt), and Fact.notDecreasing is opaque: the model does not say what
// Go does if the measure does not get smaller. The proof of a contract must
// then show that this branch is not reached, so the measure is an
// obligation of the proof, as the decreasing clause of a loop is, and a
// wrong measure makes the proof fail. It cannot make the model wrong: a call
// in the first branch does what Go does.
//
// An error postcondition of True (//lean:may_panic) would let a proof ignore
// the opaque call, so such a function cannot reach a recursive function
// (checkRecursionPanic).

// recCycle is a set of functions that call each other: a function that calls
// itself, or a strongly connected set of the calls of the package.
type recCycle struct {
	funcs []*ast.FuncDecl // in the order of the source
	// bad is why the model does not have the cycle ("" if it has).
	bad string
}

// callEdges gives the functions of the package that fd uses, in the order
// of the body: a call, a function or a method as a value, the MarshalText
// method that encoding/json.Marshal calls, each implementation of an
// interface method, and what the Less method uses that the model of a
// sort.Sort in fd has inline (inspectSortCallbacks).
func (t *translator) callEdges(fd *ast.FuncDecl, byObj map[types.Object]*ast.FuncDecl) []callEdge {
	var out []callEdge
	inLess := false
	visit := func(callee *ast.FuncDecl, how string) {
		if inLess {
			how = "the Less method that sort.Sort calls"
		}
		out = append(out, callEdge{callee, how})
	}
	direct := map[*ast.Ident]bool{}
	started := map[*ast.CallExpr]string{}
	t.inspectSortCallbacks(fd.Body, func(n ast.Node) bool {
		if n != nil {
			inLess = n.Pos() < fd.Body.Pos() || n.Pos() >= fd.Body.End()
		}
		switch n := n.(type) {
		case *ast.DeferStmt:
			started[n.Call] = "a deferred call"
		case *ast.GoStmt:
			started[n.Call] = "a go statement"
		case *ast.Ident:
			// A function or a method as a value (issue #91). The function
			// that a call names is an edge of the call.
			if fn, ok := t.info.Uses[n].(*types.Func); ok && !direct[n] {
				if callee, ok := byObj[fn.Origin()]; ok {
					visit(callee, "a function value")
				}
			}
		case *ast.CallExpr:
			// encoding/json.Marshal calls the statically selected MarshalText.
			if method := t.json.marshalText[n]; method != nil {
				if callee := byObj[method]; callee != nil {
					visit(callee, "the MarshalText method that json.Marshal calls")
				} else {
					t.rejectJSONMarshalText(n, "the selected MarshalText method has no translated body")
				}
			}
			if fn := t.calledFunc(n); fn != nil {
				if callee, ok := byObj[fn.Origin()]; ok {
					if id := calleeIdent(n); id != nil {
						direct[id] = true
					}
					visit(callee, started[n])
				}
			}
			// A call of an interface method calls each implementation.
			for _, m := range t.implMethods(n) {
				if callee, ok := byObj[m.Origin()]; ok {
					visit(callee, "an interface method")
				}
			}
		}
		return true
	})
	return out
}

// calleeIdent gives the identifier that names the function of a call: F in
// F(x), F[int](x), pkg.F(x) and x.F().
func calleeIdent(c *ast.CallExpr) *ast.Ident {
	fun := ast.Unparen(c.Fun)
	switch ix := fun.(type) {
	case *ast.IndexExpr:
		fun = ast.Unparen(ix.X)
	case *ast.IndexListExpr:
		fun = ast.Unparen(ix.X)
	}
	return identOf(fun)
}

// callEdge is a use of a function of the package in another one: how is ""
// for a call that names the function, else what the use is.
type callEdge struct {
	to  *ast.FuncDecl
	how string
}

// findCycles finds the recursive functions of the package: t.rec has the
// cycle of each one. It gives the uses of the functions, for their order.
func (t *translator) findCycles(funcs []*ast.FuncDecl) map[*ast.FuncDecl][]callEdge {
	byObj := map[types.Object]*ast.FuncDecl{}
	for _, fd := range funcs {
		byObj[t.info.Defs[fd.Name]] = fd
	}
	t.rec = map[*types.Func]*recCycle{}
	edges := map[*ast.FuncDecl][]callEdge{}
	for _, fd := range funcs {
		edges[fd] = t.callEdges(fd, byObj)
	}
	// Tarjan's algorithm.
	index, low := map[*ast.FuncDecl]int{}, map[*ast.FuncDecl]int{}
	onStack := map[*ast.FuncDecl]bool{}
	var stack []*ast.FuncDecl
	comp := map[*ast.FuncDecl]int{}
	ncomp := 0
	var visit func(fd *ast.FuncDecl)
	visit = func(fd *ast.FuncDecl) {
		index[fd] = len(index) + 1
		low[fd] = index[fd]
		stack = append(stack, fd)
		onStack[fd] = true
		for _, e := range edges[fd] {
			if index[e.to] == 0 {
				visit(e.to)
				low[fd] = min(low[fd], low[e.to])
			} else if onStack[e.to] {
				low[fd] = min(low[fd], index[e.to])
			}
		}
		if low[fd] == index[fd] {
			for {
				last := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[last] = false
				comp[last] = ncomp
				if last == fd {
					break
				}
			}
			ncomp++
		}
	}
	for _, fd := range funcs {
		if index[fd] == 0 {
			visit(fd)
		}
	}
	t.comp = map[*types.Func]int{}
	for fd, n := range comp {
		t.comp[t.funcObj(fd)] = n + 1
	}
	cycles := map[int]*recCycle{}
	for _, fd := range funcs {
		for _, e := range edges[fd] {
			if comp[e.to] != comp[fd] {
				continue
			}
			c := cycles[comp[fd]]
			if c == nil {
				c = &recCycle{}
				cycles[comp[fd]] = c
			}
			if e.how != "" && c.bad == "" {
				c.bad = "through " + e.how + " (the model has only calls that name the function)"
			}
		}
	}
	for _, fd := range funcs {
		if c := cycles[comp[fd]]; c != nil {
			c.funcs = append(c.funcs, fd)
			t.rec[t.funcObj(fd)] = c
			if c.bad == "" {
				c.bad = t.cycleReason(fd)
			}
		}
	}
	return edges
}

// cycleReason tells why the model does not have a cycle with the function
// fd, or gives "".
func (t *translator) cycleReason(fd *ast.FuncDecl) string {
	sig := t.funcObj(fd).Type().(*types.Signature)
	switch {
	case docHas(fd.Doc, "//lean:trusted"):
		return "with a //lean:trusted function (it has no body in the model)"
	case t.recTypeParams(fd) != "":
		return t.recTypeParams(fd)
	case len(allParams(sig)) == 0:
		return "with no parameters (no measure can get smaller)"
	case fd.Recv != nil && (fd.Name.Name == "Error" || fd.Name.Name == "Unwrap") && t.errTypeOf(recvBase(sig)) != nil:
		return "with an " + fd.Name.Name + " method of an error type (the model of the error needs the method before the functions that use it)"
	}
	return ""
}

// recTypeParams tells why the model does not have a recursive function with
// the type parameters of fd, or gives "". The functions of the cycle must
// have the same type parameters, and each recursive call must pass them on:
// then all the calls of the recursion are of one instance.
func (t *translator) recTypeParams(fd *ast.FuncDecl) string {
	own := typeParamsOf(t.funcObj(fd))
	for i := 0; i < own.Len(); i++ {
		if own.At(i).Obj().Name() == "_" || len(unionTerms(own.At(i))) > 0 {
			return "with a type parameter that has no name or that has a constraint with a union"
		}
	}
	cycle := t.rec[t.funcObj(fd)]
	why := ""
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || why != "" {
			return why == ""
		}
		fn := t.calledFunc(c)
		if fn == nil || t.comp[fn.Origin()] != t.comp[t.funcObj(fd)] || cycle == nil {
			return true
		}
		theirs := typeParamsOf(fn.Origin())
		same := theirs.Len() == own.Len()
		args := t.typeArgsOf(c, fn)
		for i := 0; same && i < own.Len(); i++ {
			same = theirs.At(i).Obj().Name() == own.At(i).Obj().Name() && args != nil && i < args.Len() &&
				types.Identical(args.At(i), own.At(i)) &&
				types.TypeString(theirs.At(i).Constraint(), nil) == types.TypeString(own.At(i).Constraint(), nil)
		}
		if !same {
			why = "with type parameters, where a recursive call does not pass on the type parameters of its function by the same names"
		}
		return true
	})
	return why
}

// typeParamsOf gives the type parameters of a function, or of the receiver
// of a method.
func typeParamsOf(fn *types.Func) *types.TypeParamList {
	sig := fn.Type().(*types.Signature)
	if sig.RecvTypeParams().Len() > 0 {
		return sig.RecvTypeParams()
	}
	return sig.TypeParams()
}

// typeArgsOf gives the type arguments of a call of fn: those of the receiver
// for a method.
func (t *translator) typeArgsOf(c *ast.CallExpr, fn *types.Func) *types.TypeList {
	if fn.Type().(*types.Signature).Recv() == nil {
		return t.info.Instances[calleeIdent(c)].TypeArgs
	}
	sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	s := t.info.Selections[sel]
	if s == nil || s.Kind() != types.MethodVal || len(s.Index()) != 1 {
		return nil
	}
	if named := recvNamed(fn.Type().(*types.Signature)); named != nil {
		return named.TypeArgs()
	}
	return nil
}

// recvBase gives the type of the receiver of a method, without the pointer.
func recvBase(sig *types.Signature) types.Type {
	rt := sig.Recv().Type()
	if p, ok := rt.(*types.Pointer); ok {
		return p.Elem()
	}
	return rt
}

// checkRecursive checks that the model has the function of the context, if it
// is recursive, and sets recOwn.
func (f *funcCtx) checkRecursive() {
	t := f.t
	c := t.rec[t.funcObj(f.fd)]
	if c == nil {
		return
	}
	f.recOwn = t.funcLeanName(t.funcObj(f.fd)) + ".measure" + typeArgsText(t.recTParams(t.funcObj(f.fd)))
	for _, p := range allParams(f.sig) {
		f.recOwn += " " + f.paramNames[p]
	}
	switch {
	case c.bad != "":
		t.unsupported(f.fd, "recursive functions "+c.bad)
	case f.heap:
		t.unsupported(f.fd, "recursive functions that use //lean:heap nodes or package-level variables that change")
	case f.io:
		t.unsupported(f.fd, "recursive functions that read an input (the clock, a file, a reader, or s == nil for a slice s that can be empty)")
	case f.recMeasure == "":
		t.errorf(f.fd.Pos(), noMeasure)
	}
}

// noMeasure is the error of a recursive function with no measure.
const noMeasure = "a recursive function needs a //lean:decreases comment in its doc comment, so that the proof shows that it terminates"

// measure reads the //lean:decreases line of the function. It is an
// expression of the parameters at the call.
func (f *funcCtx) measure(d directive) {
	t := f.t
	switch {
	case t.rec[t.funcObj(f.fd)] == nil:
		t.errorf(d.pos, "//lean:decreases on a function that does not call itself; put the measure of a loop directly before the for")
	case f.recMeasure != "":
		t.errorf(d.pos, "a function can have only one //lean:decreases")
	default:
		f.recMeasure = f.specExpr(d, f.fd.Body.Lbrace, nil, true)
	}
}

// recCall gives the Lean function to apply to the arguments of a call of fn
// in the function of the context: its name, or for a call in a cycle of
// recursive functions, the function that asks if the measure gets smaller.
func (f *funcCtx) recCall(name string, fn *types.Func) string {
	t := f.t
	if f.fd == nil {
		return name
	}
	c := t.rec[t.funcObj(f.fd)]
	if c == nil || c.bad != "" || t.rec[fn.Origin()] != c {
		return name
	}
	if f.recOwn == "" {
		return t.unsupported(f.fd, "a recursive call outside the body of its function")
	}
	if strings.HasPrefix(name, "_root_.") {
		// The model of this method reads the short name as a member of its
		// type (qualified), and Lean has no full name for a function that is
		// not complete.
		return t.unsupported(f.fd, "recursive functions where a method calls a function that has the name of a method or a field of its type")
	}
	// The type arguments are those of the function (recTypeParams).
	name, _, _ = strings.Cut(name, " ")
	var binders, args []string
	for _, p := range allParams(fn.Type().(*types.Signature)) {
		n := f.tmp("a")
		binders = append(binders, fmt.Sprintf("(%s : %s)", n, t.leanType(p.Type(), f.fd)))
		args = append(args, n)
	}
	as := strings.TrimPrefix(typeArgsText(t.recTParams(fn.Origin()))+" "+strings.Join(args, " "), " ")
	return fmt.Sprintf("(fun %s => if rec_lt : %s.measure %s < %s then %s %s else %s.notDecreasing %s)",
		strings.Join(binders, " "), name, as, f.recOwn, name, as, name, as)
}

// recTParams gives the Lean names of the type parameters of a recursive
// function.
func (t *translator) recTParams(fn *types.Func) []string {
	var out []string
	for i, l := 0, typeParamsOf(fn); i < l.Len(); i++ {
		out = append(out, leanName(l.At(i).Obj().Name()))
	}
	return out
}

// typeArgsText passes the type parameters by their names, with a space
// before each: Lean cannot infer one that no parameter has.
func typeArgsText(tparams []string) string {
	var b strings.Builder
	for _, tp := range tparams {
		if tp != "_" { // an instance, which Lean finds
			fmt.Fprintf(&b, " (%s := %s)", tp, tp)
		}
	}
	return b.String()
}

// recPrelude gives the definitions that the model of a recursive function
// needs before it: the measure, and the opaque result of a call whose
// measure does not get smaller, with the spec that makes a proof show that
// there is no such call.
func (f *funcCtx) recPrelude(name string, tbinders, binders, tparams, params []string, resultType string) string {
	bs, ps := strings.Join(slices.Concat(tbinders, binders), " "), strings.TrimPrefix(typeArgsText(tparams)+" "+strings.Join(params, " "), " ")
	arg := params[0]
	if len(params) > 1 {
		arg = "(" + strings.Join(params, ", ") + ")"
	}
	goName := f.fd.Name.Name
	var b strings.Builder
	fmt.Fprintf(&b, "/-- The `//lean:decreases` measure of `%s`. -/\n", goName)
	fmt.Fprintf(&b, "@[go_simp] abbrev %s.measure %s : Nat := %s\n\n", name, bs, f.recMeasure)
	fmt.Fprintf(&b, "/-- A recursive call of `%s` whose measure does not get smaller: the model does not know what it does. -/\n", goName)
	// The panic has the name too: go2lean run-diff reads it from the result
	// of a call that Lean computed once, which prints the placeholder once.
	fmt.Fprintf(&b, "opaque %s.notDecreasing %s : GoM %s :=\n  placeholderOn %q %s fun _ => .error (.panic %q)\n\n", name, bs, atom(resultType), name+notDecreasing, arg, StopPrefix+name+notDecreasing)
	fmt.Fprintf(&b, "/-- A proof must show that `%s` makes no such call. -/\n", goName)
	fmt.Fprintf(&b, "@[spec] theorem %s.notDecreasing_spec %s :\n    ⦃ False ⦄ %s.notDecreasing %s ⦃ fun _ => False ⦄ := ⟨fun h => h.elim⟩\n", name, bs, name, ps)
	return b.String()
}

// notDecreasing ends the name of the placeholder of a recursive call whose
// measure does not get smaller.
const notDecreasing = ".notDecreasing"

// StopPrefix starts the message of the panic of that placeholder. The model
// of a panic of the program never has it (panicValue).
const StopPrefix = "go2lean:\x01 "

// IsNotDecreasing tells if a placeholder of the model is that of a recursive
// call whose measure does not get smaller.
func IsNotDecreasing(placeholder string) bool { return strings.HasSuffix(placeholder, notDecreasing) }

// recText gives the parts of the text of a recursive function. def is the
// definition, without its termination proof.
func (f *funcCtx) recText(name, def string, tbinders, binders, tparams, params []string, resultType string, requires, ensures []string) recParts {
	if f.recMeasure == "" || len(params) == 0 {
		return recParts{} // checkRecursive gave the error
	}
	def += fmt.Sprintf("termination_by %s.measure%s %s\ndecreasing_by all_goals exact rec_lt\n", name, typeArgsText(tparams), strings.Join(params, " "))
	spec := f.specText(name, tbinders, binders, tparams, params, requires, ensures)
	_, triple, _ := strings.Cut(spec, ",\n    ⦃")
	return recParts{prelude: f.recPrelude(name, tbinders, binders, tparams, params, resultType), def: def,
		spec: spec + f.recBelow(name, tbinders, binders, tparams, params, "    ⦃"+triple)}
}

// cycleDecls translates the functions of a cycle. If one of them does not
// translate and nothing reachable uses it, none of them is in the model.
func (t *translator) cycleDecls(c *recCycle) (string, []Func) {
	dispatched := maps.Clone(t.dispatched)
	leaveOut := func(fd *ast.FuncDecl) (string, []Func) {
		t.dispatched = dispatched
		for _, g := range c.funcs {
			t.drop(t.funcObj(g), t.fset.Position(g.Pos()), "it is recursive through "+fd.Name.Name+", which is left out")
		}
		return "", nil
	}
	for _, fd := range c.funcs {
		if t.scope.dropped[t.funcObj(fd)] {
			return leaveOut(fd)
		}
	}
	var before strings.Builder
	var parts []recParts
	var made []Func
	var names []string
	for _, fd := range c.funcs {
		fobj := t.funcObj(fd)
		if !t.attempt(fobj, fd, func() {
			before.WriteString(t.dispatchers(fd))
			fn := t.funcDecl(fd)
			parts = append(parts, fn.rec)
			made = append(made, t.madeFunc(fd, fn))
			names = append(names, fn.name)
		}) {
			return leaveOut(fd)
		}
	}
	for i := range made {
		made[i].Cycle = names
	}
	return before.String() + recGroup(parts), made
}

// recBelow gives the contract of a recursive function for the calls with a
// measure less than bound, which the proof uses for the recursive calls.
func (f *funcCtx) recBelow(name string, tbinders, binders, tparams, params []string, spec string) string {
	var b strings.Builder
	bound := unusedName("bound", params)
	fmt.Fprintf(&b, "\n/-- The contract of `%s` for the calls with a measure less than `%s`: a proof goes by induction on it. -/\n", f.fd.Name.Name, bound)
	tb := ""
	if len(tbinders) > 0 {
		tb = strings.Join(tbinders, " ") + " "
	}
	fmt.Fprintf(&b, "abbrev %s.specBelow %s(%s : Nat) : Prop :=\n", name, tb, bound)
	fmt.Fprintf(&b, "  ∀ %s, %s.measure%s %s < %s →\n%s", strings.Join(binders, " "), name, typeArgsText(tparams), strings.Join(params, " "), bound, spec)
	return b.String()
}

// unusedName gives name, with primes if it is one of the Lean names in used.
func unusedName(name string, used []string) string {
	for slices.Contains(used, name) {
		name += "'"
	}
	return name
}

// recGroup joins the parts of the functions of a cycle: Lean needs the
// definitions of functions that call each other in one mutual block.
func recGroup(parts []recParts) string {
	var b strings.Builder
	for _, p := range parts {
		b.WriteString("\n" + p.prelude)
	}
	if len(parts) > 1 {
		b.WriteString("\nmutual\n")
	}
	for _, p := range parts {
		b.WriteString("\n" + p.def)
	}
	if len(parts) > 1 {
		b.WriteString("\nend\n")
	}
	for _, p := range parts {
		b.WriteString(p.spec)
	}
	return b.String()
}

// recParts is the text of a recursive function: what comes before its
// definition, the definition, and its contract.
type recParts struct{ prelude, def, spec string }

// recProofStub gives the default proof of the contracts of the functions of
// a cycle: by induction on a bound of the measure, all together.
func recProofStub(fns []Func) string {
	var b strings.Builder
	first := fns[0].Name
	// The names of the proof, which a parameter can have too.
	used, below := slices.Clone(fns[0].TypeParams), []string(nil)
	// The functions of a cycle have the same type parameters.
	targs, tb := typeArgsText(fns[0].TypeParams), ""
	if len(fns[0].TypeBinders) > 0 {
		tb = strings.Join(fns[0].TypeBinders, " ") + " "
	}
	for _, fn := range fns {
		used = append(used, fn.Params...)
	}
	bound, hyp, ih := unusedName("bound", used), unusedName("below", used), unusedName("ih", used)
	for _, fn := range fns {
		below = append(below, fn.Name+".specBelow"+targs+" "+bound)
	}
	fmt.Fprintf(&b, "theorem %s.correct_below "+tb+"(%s : Nat) : %s := by\n", first, bound, strings.Join(below, " ∧ "))
	fmt.Fprintf(&b, "  induction %s with\n  | zero =>\n", bound)
	refine := func(ind string) {
		if len(fns) > 1 {
			b.WriteString(ind + "refine ⟨" + strings.TrimSuffix(strings.Repeat("?_, ", len(fns)), ", ") + "⟩\n")
		}
	}
	refine("    ")
	fmt.Fprintf(&b, "    all_goals (intros; omega)\n  | succ %s %s =>\n", bound, ih)
	names := []string{ih}
	if len(fns) > 1 {
		names = nil
		for i := range fns {
			names = append(names, unusedName(fmt.Sprintf("ih%d", i+1), used))
		}
		b.WriteString("    obtain ⟨" + strings.Join(names, ", ") + "⟩ := " + ih + "\n")
	}
	refine("    ")
	for _, fn := range fns {
		ind := "    "
		if len(fns) > 1 {
			b.WriteString("    · -- " + fn.Name + "\n")
			ind = "      "
		}
		fmt.Fprintf(&b, "%sintro %s %s\n", ind, strings.Join(fn.Params, " "), hyp)
		for _, l := range strings.Split(strings.TrimSuffix(funcParamHyps(fn), "\n"), "\n") {
			if l != "" {
				b.WriteString(ind + strings.TrimPrefix(l, "  ") + "\n")
			}
		}
		fmt.Fprintf(&b, "%srw [%s]\n%stry dsimp only\n", ind, fn.Name, ind)
		fmt.Fprintf(&b, "%sgo_verify [%s]\n", ind, strings.Join(names, ", "))
	}
	for i, fn := range fns {
		proj := ""
		if len(fns) > 1 {
			proj = strings.Repeat(".2", i)
			if i < len(fns)-1 {
				proj += ".1"
			}
		}
		ps := strings.Join(fn.Params, " ")
		if targs != "" {
			fmt.Fprintf(&b, "\ntheorem %s.correct : %s.spec := by\n  intro %s %s\n  exact (%s.correct_below%s (%s.measure%s %s + 1))%s %s (Nat.lt_succ_self _)\ngo_spec %s.correct\n",
				fn.Name, fn.Name, strings.Join(fn.TypeParams, " "), ps, first, targs, fn.Name, targs, ps, proj, ps, fn.Name)
			continue
		}
		fmt.Fprintf(&b, "\ntheorem %s.correct : %s.spec := fun %s =>\n  (%s.correct_below (%s.measure %s + 1))%s %s (Nat.lt_succ_self _)\ngo_spec %s.correct\n",
			fn.Name, fn.Name, ps, first, fn.Name, ps, proj, ps, fn.Name)
	}
	return b.String()
}

// cycleStub gives the proof stub of the cycle of fn at its first function
// that has no proof in existing, and "" at the others.
func cycleStub(res *Result, fn Func, existing string) string {
	var fns []Func
	for _, g := range res.Funcs {
		if slices.Contains(fn.Cycle, g.Name) && !strings.Contains(existing, "theorem "+g.Name+".correct ") {
			fns = append(fns, g)
		}
	}
	if len(fns) == 0 || fns[0].Name != fn.Name {
		return ""
	}
	return recProofStub(fns)
}

// recTainted computes, once, the functions of the package that reach a
// recursive function (see taintFrom).
func (t *translator) recTainted() {
	if t.recTaint != nil {
		return
	}
	t.recTaint = t.taintFrom(func(n ast.Node) bool {
		fd, ok := n.(*ast.FuncDecl)
		return ok && t.rec[t.funcObj(fd)] != nil
	}, t.recDepTainted)
}

// recDepTainted tells whether u, a function of another package of the
// program, reaches a recursive function.
func (t *translator) recDepTainted(u types.Object) bool {
	f, ok := u.(*types.Func)
	if !ok || !t.isDep(u.Pkg()) {
		return false
	}
	m := t.depModelOf(f)
	return m.err == nil && m.recTaint[funcKey(f)]
}

// recTaintNames gives the functions of the package that reach a recursive
// function, by funcKey, for the packages that use it (see depModel).
func (t *translator) recTaintNames() map[string]bool {
	t.recTainted()
	out := map[string]bool{}
	for obj := range t.recTaint {
		if f, ok := obj.(*types.Func); ok {
			out[funcKey(f)] = true
		}
	}
	return out
}

// checkRecursionPanic rejects a recursive function in a function with
// //lean:may_panic. Its error postcondition is True, so a proof need not
// show that the measure gets smaller: the contract could be proved of a
// call that does not end, or that returns a value that the model does not
// know. Without //lean:may_panic the proof must show it.
func (f *funcCtx) checkRecursionPanic() {
	if !docHas(f.fd.Doc, "//lean:may_panic") || f.fd.Body == nil {
		return
	}
	t := f.t
	const what = "in a function with //lean:may_panic"
	const why = "the proof of a function with //lean:may_panic need not show that the //lean:decreases measure of a recursive call gets smaller, so a contract could be proved of a call that does not end (issue #797)"
	if t.rec[t.funcObj(f.fd)] != nil {
		t.unsupportedFix(f.fd, "recursion "+what, why, "Remove //lean:may_panic, and exclude the inputs that panic with //lean:requires")
		return
	}
	t.recTainted()
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		for _, u := range t.capUsesIn(n) {
			if t.recTaint[u] || t.recDepTainted(u) {
				t.unsupportedFix(n, "a use of "+u.Name()+" "+what+", which reaches a recursive function", why,
					"Do not use it in a function with //lean:may_panic")
				break
			}
		}
		return true
	})
}
