package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"path/filepath"
	"strconv"
	"strings"
)

// A function with //lean:system in its doc comment starts a concurrent
// program. It and the functions that it starts with `go` (and that those
// start) become a Go2Lean.Conc.Sys: one list of instructions for each
// function. The proof stub proves with the Lean kernel that no reachable
// state is deadlocked or panicked (see lean/Go2Lean/Conc.lean).
//
// The goroutines communicate with channels, and synchronize with
// sync.WaitGroup, sync.Mutex and sync.RWMutex. A variable that two goroutines can use is a
// cell of the state, and a data race on it is a bad state (sysshared.go).
// Values are integers, and lists of values for structs, arrays, slices and
// maps (sysvalues.go).

// sysFunc is the translation of one function of a system.
type sysFunc struct {
	fd      *ast.FuncDecl
	lit     *ast.FuncLit // the function literal, for a go func() {...}()
	invInfo *types.Info  // the types of a //lean:always condition, while it is translated
	fid     int
	index   map[*ast.FuncDecl]int // the number of each function of the system
	code    []string              // Lean Instr terms
	pos     []string
	locals  map[types.Object]int
	params  map[types.Object]bool // the parameters
	invEnv  []types.Object        // the variables of the quantifiers around a condition
	nlocals int
	freeze  bool // placeOf copies each index to a new local
	depth   int  // the number of statement lists around a statement: 1 at the top level of the body
	loops   []loopLabels
	defers  []sysDefer
	t       *translator
	fixups  []fixup
	labelAt map[int]int
	nextLbl int
}

// loopLabels are the targets of break and continue in a loop. A select has
// a target for break only (cont is 0): continue is for the loop around it.
type loopLabels struct{ brk, cont int }

type sysDefer struct {
	code  []string
	guard string // a local set when the defer executes
}

// fixup is an instruction with labels that are set later: render gives the
// instruction, with the instruction number of each label.
type fixup struct {
	at     int
	render func(target func(label int) int) string
}

// systemFuncs finds the functions of the systems: the //lean:system
// functions and the functions that they start with go, transitively.
func (t *translator) systemFuncs(funcs []*ast.FuncDecl) (entries []*ast.FuncDecl, members map[*ast.FuncDecl]bool) {
	byObj := map[types.Object]*ast.FuncDecl{}
	for _, fd := range funcs {
		byObj[t.info.Defs[fd.Name]] = fd
	}
	members = map[*ast.FuncDecl]bool{}
	var visit func(fd *ast.FuncDecl)
	visit = func(fd *ast.FuncDecl) {
		if members[fd] {
			return
		}
		members[fd] = true
		for _, callee := range t.sysCallees(fd, byObj) {
			visit(callee)
		}
	}
	for _, fd := range funcs {
		for _, d := range t.directives(fd.Doc) {
			if d.kind == "system" {
				entries = append(entries, fd)
				visit(fd)
			}
		}
	}
	return entries, members
}

// sysCallees gives the functions and the methods of the package that fd
// starts with go or calls, and the function literals that it starts with go,
// in the order of the code.
func (t *translator) sysCallees(fd *ast.FuncDecl, byObj map[types.Object]*ast.FuncDecl) []*ast.FuncDecl {
	var out []*ast.FuncDecl
	if fd.Body == nil {
		return nil
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.GoStmt:
			if lit, ok := ast.Unparen(n.Call.Fun).(*ast.FuncLit); ok {
				out = append(out, t.sysLit(lit))
			}
		case *ast.CallExpr:
			if callee := t.sysTarget(n, byObj); callee != nil {
				out = append(out, callee)
			}
		}
		return true
	})
	return out
}

// sysRecursion rejects a function of a system that calls itself, directly
// or through other functions: the stack of a goroutine would have no bound,
// and the program no finite number of states. (A function that starts
// itself with go is not a call.)
func (t *translator) sysRecursion(order []*ast.FuncDecl, byObj map[types.Object]*ast.FuncDecl) {
	calls := map[*ast.FuncDecl][]*ast.FuncDecl{}
	for _, fd := range order {
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.GoStmt:
				// The arguments can have calls; the function is not called.
				for _, a := range n.Call.Args {
					ast.Inspect(a, func(m ast.Node) bool {
						if c, ok := m.(*ast.CallExpr); ok {
							if callee := t.sysTarget(c, byObj); callee != nil {
								calls[fd] = append(calls[fd], callee)
							}
						}
						return true
					})
				}
				return false
			case *ast.CallExpr:
				if callee := t.sysTarget(n, byObj); callee != nil {
					calls[fd] = append(calls[fd], callee)
				}
			}
			return true
		})
	}
	// state: 1 is on the path, 2 is done.
	state := map[*ast.FuncDecl]int{}
	reported := map[*ast.FuncDecl]bool{}
	var visit func(fd *ast.FuncDecl)
	visit = func(fd *ast.FuncDecl) {
		state[fd] = 1
		for _, c := range calls[fd] {
			switch state[c] {
			case 0:
				visit(c)
			case 1:
				// c is on the path of calls to fd: it calls itself.
				if !reported[c] {
					reported[c] = true
					t.unsupported(c, "a function that calls itself in a concurrent program (the model has a finite number of states)")
				}
			}
		}
		state[fd] = 2
	}
	for _, fd := range order {
		if state[fd] == 0 {
			visit(fd)
		}
	}
}

// systemDecl translates the system that starts at entry.
func (t *translator) systemDecl(entry *ast.FuncDecl, funcs []*ast.FuncDecl) string {
	byObj := map[types.Object]*ast.FuncDecl{}
	for _, fd := range funcs {
		byObj[t.info.Defs[fd.Name]] = fd
	}
	// The functions, in the order that they are found; entry is 0.
	var order []*ast.FuncDecl
	index := map[*ast.FuncDecl]int{}
	var add func(fd *ast.FuncDecl)
	add = func(fd *ast.FuncDecl) {
		if _, ok := index[fd]; ok {
			return
		}
		index[fd] = len(order)
		order = append(order, fd)
		for _, callee := range t.sysCallees(fd, byObj) {
			add(callee)
		}
	}
	add(entry)
	t.sysByObj = byObj
	t.sysRecursion(order, byObj)
	t.sysAnalyze(order)
	if entry.Recv != nil {
		t.unsupported(entry, "//lean:system on a method (nothing gives it a receiver: use a function that makes the value)")
	}
	if sig := t.info.Defs[entry.Name].Type().(*types.Signature); sig.Params().Len() > 0 || sig.Results().Len() > 0 {
		t.unsupported(entry, "a //lean:system function with parameters or results")
	}

	var parts []string
	var invs []sysInvariant
	var main *sysFunc
	for _, fd := range order {
		sf := &sysFunc{fd: fd, lit: t.sysLitOf[fd], fid: index[fd], index: index, locals: map[types.Object]int{}, params: map[types.Object]bool{}, t: t, labelAt: map[int]int{}}
		if fd == entry {
			invs = sf.invariants()
		}
		sf.compile(index)
		if fd == entry {
			main = sf
		}
		parts = append(parts, sf.lean())
	}
	name := leanName(entry.Name.Name)
	var b strings.Builder
	pos := t.fset.Position(entry.Pos())
	if len(t.sysStrings) > 0 {
		// A string of the program is a number in the model.
		names := make([]string, len(t.sysStrings))
		for str, n := range t.sysStrings {
			names[n-1] = fmt.Sprintf("%d is %s", n, docText(strconv.Quote(str)))
		}
		fmt.Fprintf(&b, "-- The strings of the package are numbers: 0 is \"\", %s.\n", strings.Join(names, ", "))
	}
	fmt.Fprintf(&b, "/-- The concurrent program that `%s` starts (%s:%d): a state machine. -/\n",
		entry.Name.Name, filepath.Base(pos.Filename), pos.Line)
	fmt.Fprintf(&b, "def %s.system : Conc.Sys := { main := 0, funcs := [\n%s] }\n", name, strings.Join(parts, ",\n"))
	for i, inv := range invs {
		fmt.Fprintf(&b, "\n/-- `//lean:always %s` (%s): a condition over the states of `%s.system`. -/\n",
			docText(inv.text), inv.pos, name)
		fmt.Fprintf(&b, "def %s.invariant_%d : Conc.SExpr :=\n  %s\n", name, i+1, inv.lean)
		t.always = append(t.always, Always{System: name, N: i + 1, Text: inv.text})
	}
	if len(t.errs) == 0 {
		t.sysRuns = append(t.sysRuns, t.systemRun(entry, main, order))
	}
	return b.String()
}

// Always is a //lean:always condition of a system: S.invariant_N is the
// condition, and the proof stub S.always_N says that it holds in each
// reachable state.
type Always struct {
	System string
	N      int    // from 1, in the order of the comments
	Text   string // the Go expression
}

// sysInvariant is a //lean:always condition: its Go text, its position, and
// its Conc.SExpr.
type sysInvariant struct{ text, pos, lean string }

// docText makes a text safe in a Lean doc comment.
func docText(s string) string { return strings.ReplaceAll(s, "-/", "- /") }

// invariants reads the //lean:always comments of the //lean:system function.
// A condition is over the variables of the top level of the function body
// (integers, booleans and channels), with len(ch) and cap(ch). A variable
// that is shared memory, a field c.n of a struct, *p and n.Load() of an
// atomic value are the value of the cell.
//
// A variable has a value in the model before its declaration runs. For an
// integer and a boolean it is 0, the zero value. For a channel it must be
// the nil channel (len and cap are 0), and not channel 0: so the function
// starts with an assignment of -1 to each channel of a condition.
func (sf *sysFunc) invariants() []sysInvariant {
	t := sf.t
	var out []sysInvariant
	for _, d := range t.directives(sf.fd.Doc) {
		if d.kind != "always" {
			continue
		}
		e, err := parser.ParseExpr(forallRewrite(d.text))
		if err != nil {
			msg := err.Error()
			if el, ok := err.(scanner.ErrorList); ok && len(el) > 0 {
				msg = el[0].Msg
			}
			t.errorf(d.pos, "//lean:always: %s", msg)
			continue
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{},
			Defs:       map[*ast.Ident]types.Object{},
			Selections: map[*ast.SelectorExpr]*types.Selection{}}
		// The scope at the end of the body: the variables of its top level.
		if err := types.CheckExpr(t.fset, t.pkg, sf.fd.Body.Rbrace, e, info); err != nil {
			msg := err.Error()
			if te, ok := err.(types.Error); ok {
				msg = te.Msg
			}
			t.errorf(d.pos, "//lean:always: %s (a condition is over the variables of the top level of the function body)", msg)
			continue
		}
		if b, ok := info.Types[e].Type.Underlying().(*types.Basic); !ok || b.Info()&types.IsBoolean == 0 {
			t.errorf(d.pos, "//lean:always needs a condition")
			continue
		}
		before := len(t.errs)
		sf.invInfo = info
		lean := sf.stateExpr(e, info, d)
		sf.invInfo = nil
		if len(t.errs) > before {
			continue
		}
		p := t.fset.Position(d.pos)
		out = append(out, sysInvariant{text: d.text, pos: fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line), lean: lean})
	}
	return out
}

// stateExpr translates a //lean:always condition to a Conc.SExpr.
func (sf *sysFunc) stateExpr(e ast.Expr, info *types.Info, d directive) string {
	t := sf.t
	bad := func(what string) string {
		t.errorf(d.pos, "//lean:always: %s is not permitted in a condition of a concurrent program", what)
		return "(.lit 0)"
	}
	tv := info.Types[e]
	if tv.Value != nil {
		if c := t.sysConst(tv.Value); c != "" {
			return c
		}
		return bad("a constant that is not an integer, a boolean or a string")
	}
	// local gives the variable of the main goroutine for a name.
	local := func(id *ast.Ident) (int, bool) {
		v, ok := info.Uses[id].(*types.Var)
		if !ok || v.Pkg() != t.pkg || v.Parent() == t.pkg.Scope() || v.IsField() {
			return 0, false
		}
		if _, known := sf.locals[v]; !known && sf.kind(v.Type()) == "chan" {
			// Before its make, the channel is nil.
			sf.emit(sf.fd.Body, fmt.Sprintf(".assign %d (.lit (-1))", sf.local(v)))
		}
		return sf.local(v), true
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		// The variable of a forall: the nearest one is 0.
		for k := len(sf.invEnv) - 1; k >= 0; k-- {
			if sf.invEnv[k] == info.Uses[e] {
				return fmt.Sprintf("(.bound %d)", len(sf.invEnv)-1-k)
			}
		}
		i, ok := local(e)
		if !ok {
			return bad("the name " + e.Name + " (not a variable of the function)")
		}
		if _, isChan := tv.Type.Underlying().(*types.Chan); isChan || !sysVal(tv.Type) || sf.flat(info.Uses[e]) {
			return bad("the variable " + e.Name + " of type " + tv.Type.String() + " (use len or cap of a channel, and a field of a struct with a lock)")
		}
		if sf.isCell(info.Uses[e]) {
			return fmt.Sprintf("(.cell (.var %d))", i)
		}
		return fmt.Sprintf("(.var %d)", i)
	case *ast.StarExpr:
		// *p for a pointer variable of the function.
		if id, ok := ast.Unparen(e.X).(*ast.Ident); ok && sysIntBool(tv.Type) {
			if i, ok := local(id); ok && !sf.isCell(info.Uses[id]) {
				return fmt.Sprintf("(.cell (.var %d))", i)
			}
		}
		return bad("this pointer")
	case *ast.SelectorExpr:
		// c.n for a struct variable of the function.
		if slot, ft, kind, ok := sf.field(e); ok && kind == "cell" && sysVal(ft) && sf.kind(ft) != "chan" {
			return fmt.Sprintf("(.cell (.var %d))", slot)
		}
		// A field of a struct value.
		if xt, ok := info.Types[e.X]; ok && sysVal(xt.Type) {
			if st, ok := xt.Type.Underlying().(*types.Struct); ok {
				for k := 0; k < st.NumFields(); k++ {
					if st.Field(k).Name() == e.Sel.Name {
						return fmt.Sprintf("(.index %s (.lit %d))", sf.stateExpr(e.X, info, d), k)
					}
				}
			}
		}
		return bad("this field (only a field of a struct variable of the function, and not a channel)")
	case *ast.IndexExpr:
		xt := info.Types[e.X].Type
		if xt == nil || !sysVal(xt) {
			return bad("this index")
		}
		switch u := xt.Underlying().(type) {
		case *types.Slice, *types.Array:
			// An element that the value does not have is 0.
			return "(.index " + sf.stateExpr(e.X, info, d) + " " + sf.stateExpr(e.Index, info, d) + ")"
		case *types.Map:
			z := sf.zero(u.Elem())
			if !strings.HasPrefix(z, "(.lit") {
				return bad("an entry of a map of " + u.Elem().String())
			}
			return "(.mapGet " + sf.stateExpr(e.X, info, d) + " " + sf.stateExpr(e.Index, info, d) + " " + z + ")"
		}
		return bad("this index")
	case *ast.CallExpr:
		// n.Load() for an atomic value.
		if sel, ok := ast.Unparen(e.Fun).(*ast.SelectorExpr); ok && sel.Sel.Name == "Load" && len(e.Args) == 0 {
			if xt, ok := info.Types[sel.X]; ok && sysAtomic(xt.Type) {
				if _, ptr := xt.Type.(*types.Pointer); !ptr {
					if a, ok := sf.addr(sel.X); ok {
						return "(.cell " + a + ")"
					}
				}
				return bad("Load of something other than an atomic variable of the function, or a field of one")
			}
		}
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok && len(e.Args) == 1 {
			if b, ok := info.Uses[id].(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
				if at := info.Types[e.Args[0]].Type; b.Name() == "len" && sf.kind(at) != "chan" && sysVal(at) {
					if _, isString := at.Underlying().(*types.Basic); !isString {
						return "(.len " + sf.stateExpr(e.Args[0], info, d) + ")"
					}
				}
				arg, ok := ast.Unparen(e.Args[0]).(*ast.Ident)
				if ok && sf.kind(info.Types[arg].Type) == "chan" {
					if i, ok := local(arg); ok {
						return fmt.Sprintf("(.chan%s (.var %d))", strings.ToUpper(b.Name()[:1])+b.Name()[1:], i)
					}
				}
				return bad(b.Name() + " of something other than a channel variable of the function, a slice, an array or a map")
			}
		}
		// forall i < n :: body
		if lit, ok := ast.Unparen(e.Fun).(*ast.FuncLit); ok && len(e.Args) == 1 && len(lit.Body.List) == 1 {
			if ret, ok := lit.Body.List[0].(*ast.ReturnStmt); ok && len(ret.Results) == 1 && len(lit.Type.Params.List) == 1 {
				n := sf.stateExpr(e.Args[0], info, d)
				sf.invEnv = append(sf.invEnv, info.Defs[lit.Type.Params.List[0].Names[0]])
				body := sf.stateExpr(ret.Results[0], info, d)
				sf.invEnv = sf.invEnv[:len(sf.invEnv)-1]
				return "(.all " + n + " " + body + ")"
			}
		}
		return bad("this call")
	case *ast.UnaryExpr:
		switch e.Op {
		case token.NOT:
			return "(.not " + sf.stateExpr(e.X, info, d) + ")"
		case token.SUB:
			return "(.sub (.lit 0) " + sf.stateExpr(e.X, info, d) + ")"
		}
	case *ast.BinaryExpr:
		if e.Op == token.EQL || e.Op == token.NEQ {
			if xt := info.Types[e.X].Type; !sysVal(xt) || sysHasRef(xt) || sf.kind(xt) == "chan" || info.Types[e.X].IsNil() || info.Types[e.Y].IsNil() {
				return bad("a comparison of " + info.Types[e.X].Type.String())
			}
		} else if e.Op != token.LAND && e.Op != token.LOR {
			if !sysIntBool(info.Types[e.X].Type) || !sysIntBool(info.Types[e.Y].Type) {
				return bad("the operator " + e.Op.String() + " for " + info.Types[e.X].Type.String())
			}
		}
		x, y := sf.stateExpr(e.X, info, d), sf.stateExpr(e.Y, info, d)
		switch e.Op {
		case token.ADD:
			return "(.add " + x + " " + y + ")"
		case token.SUB:
			return "(.sub " + x + " " + y + ")"
		case token.MUL:
			return "(.mul " + x + " " + y + ")"
		case token.LSS:
			return "(.lt " + x + " " + y + ")"
		case token.LEQ:
			return "(.le " + x + " " + y + ")"
		case token.GTR:
			return "(.lt " + y + " " + x + ")"
		case token.GEQ:
			return "(.le " + y + " " + x + ")"
		case token.EQL:
			return "(.eq " + x + " " + y + ")"
		case token.NEQ:
			return "(.not (.eq " + x + " " + y + "))"
		case token.LAND:
			return "(.mul (.not (.not " + x + ")) (.not (.not " + y + ")))"
		case token.LOR:
			return "(.not (.mul (.not " + x + ") (.not " + y + ")))"
		}
	}
	return bad("this expression")
}

func (sf *sysFunc) lean() string {
	var pos []string
	for _, p := range sf.pos {
		pos = append(pos, fmt.Sprintf("%q", p))
	}
	return fmt.Sprintf("  { name := %q, nlocals := %d,\n    pos := [%s],\n    code := [\n      %s] }",
		sf.fd.Name.Name, sf.nlocals, strings.Join(pos, ", "), strings.Join(sf.code, ",\n      "))
}

func (sf *sysFunc) errorf(n ast.Node, what string) {
	sf.t.unsupported(n, what+" in a concurrent program")
}

// sig gives the signature of the function.
func (sf *sysFunc) sig() *types.Signature {
	if sf.lit != nil {
		return sf.t.info.Types[sf.lit].Type.(*types.Signature)
	}
	return sf.t.info.Defs[sf.fd.Name].Type().(*types.Signature)
}

// local gives the first local of a variable. A struct has one local for
// each field (see sysshared.go).
func (sf *sysFunc) local(obj types.Object) int {
	if i, ok := sf.locals[obj]; ok {
		return i
	}
	i := sf.nlocals
	sf.locals[obj] = i
	sf.nlocals += sf.widthOf(obj)
	return i
}

func (sf *sysFunc) tmp() int {
	i := sf.nlocals
	sf.nlocals++
	return i
}

func (sf *sysFunc) emit(n ast.Node, instr string) int {
	p := sf.t.fset.Position(n.Pos())
	sf.code = append(sf.code, instr)
	sf.pos = append(sf.pos, fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line))
	return len(sf.code) - 1
}

func (sf *sysFunc) newLabel() int { sf.nextLbl++; return sf.nextLbl }

func (sf *sysFunc) setLabel(l int) { sf.labelAt[l] = len(sf.code) }

func (sf *sysFunc) jmp(n ast.Node, l int) {
	at := sf.emit(n, "")
	sf.fixups = append(sf.fixups, fixup{at: at, render: func(target func(int) int) string {
		return fmt.Sprintf(".jmp %d", target(l))
	}})
}

func (sf *sysFunc) jz(n ast.Node, cond string, l int) {
	at := sf.emit(n, "")
	sf.fixups = append(sf.fixups, fixup{at: at, render: func(target func(int) int) string {
		return fmt.Sprintf(".jz %s %d", cond, target(l))
	}})
}

func (sf *sysFunc) compile(index map[*ast.FuncDecl]int) {
	sig := sf.sig()
	// The locals of the arguments, in the order that a call gives them: the
	// receiver, the parameters, and the variables that a literal uses.
	if recv := sig.Recv(); recv != nil {
		if _, ptr := recv.Type().(*types.Pointer); !ptr || sysStruct(recv.Type()) == nil {
			sf.errorf(sf.fd, "a method with a receiver that is not a pointer to a struct")
		}
		sf.local(recv)
	}
	var params []types.Object
	for i := 0; i < sig.Params().Len(); i++ {
		p := sig.Params().At(i)
		if name := sf.lockValue(p.Type()); name != "" {
			sf.errorf(sf.fd, name+" passed by value (use a pointer)")
		}
		if _, ptr := p.Type().(*types.Pointer); !ptr && sysStruct(p.Type()) != nil && sf.flat(p) {
			sf.errorf(sf.fd, "a parameter that is a struct with a lock in it, or one that the function shares (use a pointer to it)")
		}
		sf.local(p)
		sf.params[p] = true
		params = append(params, p)
	}
	if sf.lit != nil {
		for _, obj := range sf.t.sysCaptures(sf.lit) {
			sf.local(obj)
		}
	}
	for i := 0; i < sig.Results().Len(); i++ {
		r := sig.Results().At(i)
		if name := sf.lockValue(r.Type()); name != "" {
			sf.errorf(sf.fd, name+" returned by value (use a pointer)")
		}
		if flatType(r.Type()) {
			sf.errorf(sf.fd, "a result that is a pointer to a struct, or a struct with a lock in it")
		}
		if r.Name() != "" && r.Name() != "_" {
			sf.plain(r, sf.fd, "a result")
		}
	}
	// A parameter that is shared memory: a new cell with the argument.
	for _, p := range params {
		if sf.t.sysCells[p] {
			slot, tmp := sf.local(p), sf.tmp()
			sf.emit(sf.fd.Body, fmt.Sprintf(".alloc %d [(.var %d)]", tmp, slot))
			sf.emit(sf.fd.Body, fmt.Sprintf(".assign %d (.var %d)", slot, tmp))
		}
	}
	sf.index = index
	sf.block(sf.fd.Body.List, index)
	if sig.Results().Len() == 0 {
		sf.ret(sf.fd.Body.Rbrace, nil)
	} else {
		// Go requires a return before the end of a function with results;
		// this one is for a body that ends in a loop with no end.
		sf.emit(&ast.Ident{NamePos: sf.fd.Body.Rbrace}, ".halt")
	}
	for _, f := range sf.fixups {
		sf.code[f.at] = f.render(func(l int) int { return sf.labelAt[l] })
	}
}

// ret runs the deferred calls, the last one first, and returns the values
// to the caller. With no caller, the goroutine is at its end. In Go the
// values of a return are computed before the deferred calls run; the
// deferred calls of the model (wait group and mutex methods)
// do not change a variable, so the order makes no difference.
func (sf *sysFunc) ret(at token.Pos, vals []string) {
	n := &ast.Ident{NamePos: at}
	for i := len(sf.defers) - 1; i >= 0; i-- {
		d := sf.defers[i]
		var skip int
		if d.guard != "" {
			skip = sf.newLabel()
			sf.jz(n, d.guard, skip)
		}
		for _, in := range d.code {
			sf.emit(n, in)
		}
		if d.guard != "" {
			sf.setLabel(skip)
		}
	}
	sf.emit(n, fmt.Sprintf(".ret [%s]", strings.Join(vals, ", ")))
}

// results gives the values of a return with no expressions: the named
// results of the function.
func (sf *sysFunc) results() []string {
	sig := sf.sig()
	var vals []string
	for i := 0; i < sig.Results().Len(); i++ {
		vals = append(vals, fmt.Sprintf("(.var %d)", sf.local(sig.Results().At(i))))
	}
	return vals
}

func (sf *sysFunc) block(list []ast.Stmt, index map[*ast.FuncDecl]int) {
	sf.depth++
	for _, s := range list {
		sf.stmt(s, index)
	}
	sf.depth--
}

func (sf *sysFunc) stmt(s ast.Stmt, index map[*ast.FuncDecl]int) {
	t := sf.t
	sf.orderCheck(s)
	switch s := s.(type) {
	case *ast.EmptyStmt:
	case *ast.BlockStmt:
		sf.block(s.List, index)
	case *ast.DeclStmt:
		g := s.Decl.(*ast.GenDecl)
		if g.Tok == token.CONST {
			return
		}
		for _, sp := range g.Specs {
			vs, ok := sp.(*ast.ValueSpec)
			if !ok {
				sf.errorf(s, "this declaration")
				continue
			}
			if len(vs.Values) == 1 && len(vs.Names) > 1 {
				// var v, ok = <-ch and var a, b = f() (issue #1022).
				var lhs []ast.Expr
				for _, id := range vs.Names {
					lhs = append(lhs, id)
				}
				sf.assignStmt(&ast.AssignStmt{Lhs: lhs, TokPos: vs.Pos(), Tok: token.DEFINE, Rhs: vs.Values})
				continue
			}
			for i, id := range vs.Names {
				obj := t.info.Defs[id]
				if obj == nil {
					continue
				}
				if i < len(vs.Values) {
					sf.assign(id, vs.Values[i], s)
					continue
				}
				if st := sysStruct(obj.Type()); st != nil && sf.flat(obj) {
					if _, ptr := obj.Type().(*types.Pointer); ptr {
						// In Go the pointer is nil. The model has no nil
						// pointer to a struct.
						sf.errorf(s, "a pointer to a struct with no value")
						sf.local(obj)
						continue
					}
					sf.allocStruct(sf.local(obj), st, nil, s)
					continue
				}
				if sf.isCell(obj) {
					z := "(.lit 0)"
					if !sysAtomic(obj.Type()) {
						z = sf.zero(obj.Type())
					}
					sf.emit(s, fmt.Sprintf(".alloc %d [%s]", sf.local(obj), z))
					continue
				}
				if _, ok := types.Unalias(obj.Type()).(*types.Pointer); ok && sf.kind(obj.Type()) != "" {
					// In Go the pointer is nil, and a call of its methods panics.
					sf.errorf(s, "a pointer to a synchronization primitive with no value")
					sf.local(obj)
					continue
				}
				switch sf.kind(obj.Type()) {
				case "chan":
					// A nil channel (issue #185).
					sf.emit(s, fmt.Sprintf(".assign %d (.lit (-1))", sf.local(obj)))
				case "wg", "mutex", "rwmutex":
					sf.makeSync(s, sf.kind(obj.Type()), sf.local(obj))
				default:
					z := "(.lit 0)"
					if _, ptr := obj.Type().(*types.Pointer); !ptr {
						z = sf.zero(obj.Type())
					}
					sf.emit(s, fmt.Sprintf(".assign %d %s", sf.local(obj), z))
				}
			}
		}
	case *ast.AssignStmt:
		sf.assignStmt(s)
	case *ast.IncDecStmt:
		op := ".add"
		if s.Tok == token.DEC {
			op = ".sub"
		}
		next := func(old string) string {
			return sysWrap(t.info.TypeOf(s.X), "("+op+" "+old+" (.lit 1))")
		}
		if a, ok := sf.addr(s.X); ok {
			// A read and then a write: two steps, as in Go.
			sf.emit(s, fmt.Sprintf(".store %s %s false", a, next(sf.load(s, a))))
			return
		}
		if p, ok := sf.placeOf(s.X); ok && len(p.steps) > 0 {
			sf.writePlace(p, sf.rootValue(p, s), next, s)
			return
		}
		obj := sf.varOf(s.X)
		if obj == nil {
			return
		}
		v := sf.local(obj)
		sf.emit(s, fmt.Sprintf(".assign %d %s", v, next(fmt.Sprintf("(.var %d)", v))))
	case *ast.SendStmt:
		sf.emit(s, fmt.Sprintf(".send %s %s", sf.expr(s.Chan), sf.sendValue(s)))
	case *ast.ExprStmt:
		sf.callStmt(s.X, s)
	case *ast.GoStmt:
		callee := sf.callee(s.Call)
		lit, isLit := ast.Unparen(s.Call.Fun).(*ast.FuncLit)
		if isLit {
			callee = t.sysLit(lit)
		}
		if callee == nil {
			if !sf.libraryCall(s.Call) {
				sf.errorf(s, "go of something other than a function of the package or a function literal")
			}
			return
		}
		for _, a := range s.Call.Args {
			// The new goroutine has the elements, and this one must not.
			if sysHasRef(t.info.Types[a].Type) && !sf.owned(a) && !sf.frozen(a) {
				sf.errorf(a, "a slice or a map for a new goroutine that this one can still change (use slices.Clone or maps.Clone)")
			}
		}
		args := sf.args(s.Call, callee)
		if isLit {
			args = append(args, sf.captureArgs(lit, s)...)
		}
		sf.emit(s, fmt.Sprintf(".spawn %d [%s]", index[callee], strings.Join(args, ", ")))
	case *ast.DeferStmt:
		for _, loop := range sf.loops {
			if loop.cont != 0 {
				sf.errorf(s, "a deferred call in a loop (the model has no unbounded defer stack)")
				sf.insideDefer(s.Call)
				return
			}
		}
		if sel, ok := ast.Unparen(s.Call.Fun).(*ast.SelectorExpr); ok {
			if op := rwMutexOp(sel.Sel.Name); sf.kind(t.info.Types[sel.X].Type) == "rwmutex" && op != "" {
				sf.deferRWMutex(s, sel, op)
				return
			}
		}
		if sf.callee(s.Call) != nil {
			// Go computes the arguments at the defer; the model would
			// compute them at the return.
			sf.errorf(s, "defer of a function of the package")
			return
		}
		if _, isLit := ast.Unparen(s.Call.Fun).(*ast.FuncLit); isLit {
			sf.errorf(s, "defer of a function literal")
			sf.insideDefer(s.Call)
			return
		}
		// Go computes the arguments at the defer statement: each one that
		// is not a constant goes to a new local here (issue #261).
		call := &ast.CallExpr{Fun: s.Call.Fun, Lparen: s.Call.Lparen, Rparen: s.Call.Rparen}
		atDefer := func(e ast.Expr) ast.Expr {
			tmp := sf.tmp()
			sf.emit(s, fmt.Sprintf(".assign %d %s", tmp, sf.expr(e)))
			id := &ast.Ident{NamePos: e.Pos(), Name: "the argument of the deferred call"}
			v := types.NewVar(e.Pos(), t.pkg, id.Name, t.info.Types[e].Type)
			t.info.Uses[id] = v
			t.info.Types[id] = t.info.Types[e]
			sf.locals[v] = tmp
			return id
		}
		for _, a := range s.Call.Args {
			tv := t.info.Types[a]
			if u, ok := ast.Unparen(a).(*ast.UnaryExpr); tv.Value != nil || tv.IsNil() || (ok && u.Op == token.AND) {
				if ok && u.Op == token.AND && sf.pointerMoves(u.X) {
					sf.errorf(a, "a deferred call with an address in a pointer that the function assigns again (give the address to a variable first)")
				}
				call.Args = append(call.Args, a)
				continue
			}
			call.Args = append(call.Args, atDefer(a))
		}
		switch fn := ast.Unparen(s.Call.Fun).(type) {
		case *ast.Ident:
			if b, ok := t.info.Uses[fn].(*types.Builtin); ok && b.Name() == "delete" {
				// The model would delete from a copy of the map.
				sf.errorf(s, "defer of delete")
				return
			}
		case *ast.SelectorExpr:
			// The receiver is the one at the defer, also if the function
			// assigns the pointer after it.
			if !sf.pointerMoves(fn.X) {
				break
			}
			if _, ptr := types.Unalias(t.info.Types[fn.X].Type).(*types.Pointer); !ptr && sf.kind(t.info.Types[fn.X].Type) == "" {
				sf.errorf(s, "a deferred method of a field of a pointer that the function assigns again (give the address of the field to a variable first)")
				return
			}
			call.Fun = &ast.SelectorExpr{X: atDefer(fn.X), Sel: fn.Sel}
		}
		guard := ""
		if sf.depth > 1 {
			// The defer can be in a branch that does not run.
			active := sf.tmp()
			sf.emit(s, fmt.Sprintf(".assign %d (.lit 1)", active))
			guard = fmt.Sprintf("(.var %d)", active)
		}
		before := len(sf.code)
		saved := sf.code
		savedPos := sf.pos
		sf.callStmt(call, s)
		if len(sf.code) > before+1 {
			// A read of shared memory for the receiver of the call: Go reads
			// at the defer, and the model would read at the return.
			sf.errorf(s, "defer of a call that reads a shared variable")
		}
		instrs := append([]string{}, sf.code[before:]...)
		sf.code, sf.pos = saved[:before], savedPos[:before]
		sf.defers = append(sf.defers, sysDefer{code: instrs, guard: guard})
	case *ast.ReturnStmt:
		var vals []string
		if len(s.Results) == 0 {
			vals = sf.results()
		}
		given := map[types.Object]bool{}
		for i, r := range s.Results {
			if sysHasRef(t.info.Types[r].Type) && !sf.owned(r) {
				// The caller gets the elements: no other variable can keep them.
				if obj, ok := sf.localRoot(r); !ok || sf.t.sysParamObj[obj] {
					sf.errorf(r, "a return of a slice or a map that is not a variable of the function (use slices.Clone or maps.Clone)")
				} else if given[obj] {
					sf.errorf(r, "a return of two values with the elements of "+obj.Name()+" (use slices.Clone or maps.Clone)")
				} else if sf.t.sysGiven[obj] {
					sf.errorf(r, "a return of "+obj.Name()+", a slice or a map that another goroutine has (use slices.Clone or maps.Clone)")
				} else {
					given[obj] = true
				}
			}
			if sig := sf.sig(); i < sig.Results().Len() {
				vals = append(vals, sf.exprOf(r, sig.Results().At(i).Type()))
			} else {
				vals = append(vals, sf.expr(r))
			}
		}
		if sig := sf.sig(); len(vals) != sig.Results().Len() {
			// return f() of a function with more than one result.
			sf.errorf(s, "this return")
			return
		}
		sf.ret(s.Pos(), vals)
	case *ast.SelectStmt:
		sf.selectStmt(s, index)
	case *ast.IfStmt:
		if s.Init != nil {
			sf.stmt(s.Init, index)
		}
		elseL, endL := sf.newLabel(), sf.newLabel()
		sf.jz(s, sf.expr(s.Cond), elseL)
		sf.block(s.Body.List, index)
		sf.jmp(s, endL)
		sf.setLabel(elseL)
		if s.Else != nil {
			sf.stmt(s.Else, index)
		}
		sf.setLabel(endL)
	case *ast.ForStmt:
		if s.Init != nil {
			if init, ok := s.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
				// Go makes a new variable for each iteration; the model
				// would have one cell for all of them.
				for _, l := range init.Lhs {
					if id, ok := l.(*ast.Ident); ok && t.info.Defs[id] != nil {
						sf.plain(t.info.Defs[id], s, "a loop variable")
					}
				}
			}
			sf.stmt(s.Init, index)
		}
		top, cont, end := sf.newLabel(), sf.newLabel(), sf.newLabel()
		sf.setLabel(top)
		if s.Cond != nil {
			sf.jz(s, sf.expr(s.Cond), end)
		}
		sf.loops = append(sf.loops, loopLabels{brk: end, cont: cont})
		sf.block(s.Body.List, index)
		sf.loops = sf.loops[:len(sf.loops)-1]
		sf.setLabel(cont)
		if s.Post != nil {
			sf.stmt(s.Post, index)
		}
		sf.jmp(s, top)
		sf.setLabel(end)
	case *ast.RangeStmt:
		sf.rangeStmt(s, index)
	case *ast.BranchStmt:
		if s.Label != nil || len(sf.loops) == 0 {
			sf.errorf(s, "this "+s.Tok.String())
			return
		}
		switch s.Tok {
		case token.BREAK:
			// The innermost loop or select.
			sf.jmp(s, sf.loops[len(sf.loops)-1].brk)
		case token.CONTINUE:
			// The innermost loop: a select has no continue.
			for i := len(sf.loops) - 1; i >= 0; i-- {
				if sf.loops[i].cont != 0 {
					sf.jmp(s, sf.loops[i].cont)
					return
				}
			}
			sf.errorf(s, "this continue")
		default:
			sf.errorf(s, s.Tok.String())
		}
	default:
		sf.errorf(s, fmt.Sprintf("the statement %T", s))
		sf.insideStmt(s)
	}
}

// selectStmt translates a select. The channels and the values of the send
// cases are computed at the select, as in Go: they are expressions of the
// variables, with no effect. Each case is a jump to its body.
func (sf *sysFunc) selectStmt(s *ast.SelectStmt, index map[*ast.FuncDecl]int) {
	end := sf.newLabel()
	type selCase struct {
		lean  string // the case, with %d for the instruction of its body
		label int
		body  []ast.Stmt
		flush []func() // the writes of the received value to shared memory
	}
	var cases []selCase
	dflt := 0 // the label of the default case
	var dfltBody []ast.Stmt
	var recvFix func()
	recv := func(e ast.Expr, dst, ok int) (string, bool) {
		u, isRecv := ast.Unparen(e).(*ast.UnaryExpr)
		if !isRecv || u.Op != token.ARROW {
			return "", false
		}
		lean := fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), dst, ok)
		recvFix = func() { sf.recvZero(u.X, dst, ok, e) }
		return lean, true
	}
	for _, c := range s.Body.List {
		cc := c.(*ast.CommClause)
		l := sf.newLabel()
		var lean string
		var flush []func()
		ok := true
		switch comm := cc.Comm.(type) {
		case nil:
			dflt, dfltBody = l, cc.Body
			continue
		case *ast.SendStmt:
			lean = fmt.Sprintf(".send %s %s", sf.expr(comm.Chan), sf.sendValue(comm))
		case *ast.ExprStmt:
			lean, ok = recv(comm.X, sf.tmp(), sf.tmp())
		case *ast.AssignStmt:
			// v := <-ch, v, ok := <-ch, and the same with =.
			if len(comm.Rhs) != 1 || len(comm.Lhs) > 2 {
				ok = false
				break
			}
			if len(comm.Lhs) == 2 {
				if _, ident := ast.Unparen(comm.Lhs[1]).(*ast.Ident); !ident {
					// Go computes its index after the receive, and the first
					// target can change it (issue #992).
					sf.errorf(comm, "a case of a select with a second target that is not a variable")
				}
			}
			before := len(sf.code)
			dst, f := sf.dst(comm.Lhs[0], comm)
			if len(sf.code) != before {
				// The model would read it before the select.
				sf.errorf(comm, "a case of a select with a target whose index or pointer is in shared memory (give the value to a variable first)")
			}
			flush = append(flush, f)
			okv := sf.tmp()
			if len(comm.Lhs) == 2 {
				// Go writes it after the first target, whose index can use it
				// (issue #992).
				to, f := sf.dst(comm.Lhs[1], comm)
				if _, ident := ast.Unparen(comm.Lhs[0]).(*ast.Ident); ident {
					okv = to // no index
				} else {
					flush = append(flush, func() { sf.emit(comm, fmt.Sprintf(".assign %d (.var %d)", to, okv)) })
				}
				flush = append(flush, f)
			}
			lean, ok = recv(comm.Rhs[0], dst, okv)
			if ok {
				// The zero value first, and then the writes.
				flush = append([]func(){recvFix}, flush...)
			}
		default:
			ok = false
		}
		if !ok {
			sf.errorf(cc, "this case of a select")
			continue
		}
		cases = append(cases, selCase{lean: lean, label: l, body: cc.Body, flush: flush})
	}
	at := sf.emit(s, "")
	sf.fixups = append(sf.fixups, fixup{at: at, render: func(target func(int) int) string {
		var cs []string
		for _, c := range cases {
			cs = append(cs, fmt.Sprintf("%s %d", c.lean, target(c.label)))
		}
		d := "none"
		if dflt != 0 {
			d = fmt.Sprintf("(some %d)", target(dflt))
		}
		return fmt.Sprintf(".select [%s] %s", strings.Join(cs, ", "), d)
	}})
	sf.loops = append(sf.loops, loopLabels{brk: end})
	for _, c := range cases {
		sf.setLabel(c.label)
		for _, f := range c.flush {
			f()
		}
		sf.block(c.body, index)
		sf.jmp(s, end)
	}
	if dflt != 0 {
		sf.setLabel(dflt)
		sf.block(dfltBody, index)
		sf.jmp(s, end)
	}
	sf.loops = sf.loops[:len(sf.loops)-1]
	sf.setLabel(end)
}

// callee gives the function of the system that a call calls, or nil.
func (sf *sysFunc) callee(e ast.Expr) *ast.FuncDecl {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return nil
	}
	if fd := sf.t.sysTarget(c, sf.t.sysByObj); fd != nil {
		if _, ok := sf.index[fd]; ok {
			return fd
		}
	}
	return nil
}

// call translates dsts = f(args) for a function f of the system. It is a
// local step: the caller waits in a frame, and the function runs in the
// same goroutine.
func (sf *sysFunc) call(e ast.Expr, dsts []int, at ast.Node) {
	c := ast.Unparen(e).(*ast.CallExpr)
	fd := sf.callee(e)
	if c.Ellipsis.IsValid() || sf.t.info.Defs[fd.Name].Type().(*types.Signature).Variadic() {
		sf.errorf(at, "a call of a variadic function")
		return
	}
	for _, a := range c.Args {
		// The function reads the elements while it runs. With a shared
		// variable, the model would read them once, before the call.
		if sysHasRef(sf.t.info.Types[a].Type) && !sf.owned(a) {
			if _, ok := sf.localRoot(a); !ok {
				sf.errorf(a, "a shared slice or map as an argument (copy it to a variable with slices.Clone or maps.Clone first)")
			}
		}
	}
	var ds []string
	args := sf.args(c, fd)
	for _, d := range dsts {
		ds = append(ds, fmt.Sprint(d))
	}
	sf.emit(at, fmt.Sprintf(".call %d [%s] [%s]", sf.index[fd], strings.Join(args, ", "), strings.Join(ds, ", ")))
}

func (sf *sysFunc) rangeStmt(s *ast.RangeStmt, index map[*ast.FuncDecl]int) {
	t := sf.t
	if t.backwardRanges[s] {
		sf.errorf(s, "a range over slices.Backward in a system function")
		sf.insideRange(s)
		return
	}
	if s.Tok == token.ASSIGN {
		for _, l := range []ast.Expr{s.Key, s.Value} {
			if _, ident := l.(*ast.Ident); l != nil && !ident {
				sf.errorf(s, "range with = and a target that is not a variable")
				sf.insideRange(s)
				return
			}
		}
	}
	xt := t.info.Types[s.X].Type.Underlying()
	top, end := sf.newLabel(), sf.newLabel()
	switch xt.(type) {
	case *types.Chan:
		// for v := range ch: receive until the channel is closed and empty.
		dst := sf.tmp()
		if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
			dst = sf.plain(sf.obj(id), s, "a loop variable")
		}
		v := dst
		if s.Tok == token.ASSIGN {
			// After the loop the variable keeps the last value.
			dst = sf.tmp()
		}
		ok := sf.tmp()
		ch := sf.expr(s.X)
		if id, ok := ast.Unparen(s.X).(*ast.Ident); !ok || sf.t.sysAssigned[sf.obj(id)] {
			// Go computes the channel once, and the loop can change the
			// variable or an index (issue #990).
			tmp := sf.tmp()
			sf.emit(s, fmt.Sprintf(".assign %d %s", tmp, ch))
			ch = fmt.Sprintf("(.var %d)", tmp)
		}
		sf.setLabel(top)
		sf.emit(s, fmt.Sprintf(".recv %s %d %d", ch, dst, ok))
		sf.jz(s, fmt.Sprintf("(.var %d)", ok), end)
		if v != dst {
			sf.emit(s, fmt.Sprintf(".assign %d (.var %d)", v, dst))
		}
	case *types.Basic:
		if xt.(*types.Basic).Info()&types.IsInteger == 0 {
			// The model has a number for a string, and not its bytes.
			sf.errorf(s, "range over a string")
			sf.insideRange(s)
			return
		}
		// for i := range n
		n := sf.tmp()
		sf.emit(s, fmt.Sprintf(".assign %d %s", n, sf.expr(s.X)))
		i, v := sf.counter(s)
		sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", i))
		sf.setLabel(top)
		sf.jz(s, fmt.Sprintf("(.lt (.var %d) (.var %d))", i, n), end)
		if v != i {
			sf.emit(s, fmt.Sprintf(".assign %d (.var %d)", v, i))
		}
		cont := sf.newLabel()
		sf.loops = append(sf.loops, loopLabels{brk: end, cont: cont})
		sf.block(s.Body.List, index)
		sf.loops = sf.loops[:len(sf.loops)-1]
		sf.setLabel(cont)
		sf.emit(s, fmt.Sprintf(".assign %d (.add (.var %d) (.lit 1))", i, i))
		sf.jmp(s, top)
		sf.setLabel(end)
		return
	case *types.Slice, *types.Array:
		sf.rangeList(s, index)
		return
	case *types.Map:
		// Go gives the entries in an order that is not fixed.
		sf.errorf(s, "range over a map (the order is not fixed)")
		sf.insideRange(s)
		return
	default:
		sf.errorf(s, "range over this type")
		sf.insideRange(s)
		return
	}
	sf.loops = append(sf.loops, loopLabels{brk: end, cont: top})
	sf.block(s.Body.List, index)
	sf.loops = sf.loops[:len(sf.loops)-1]
	sf.jmp(s, top)
	sf.setLabel(end)
}

// counter gives the local that counts the iterations of a range over an
// integer, a slice or an array, and the local of the loop variable. They are
// the same one if only the loop writes it. In Go the body cannot change the
// count (issue #990).
func (sf *sysFunc) counter(s *ast.RangeStmt) (count, v int) {
	count = sf.tmp()
	id, ok := s.Key.(*ast.Ident)
	if !ok || id.Name == "_" {
		return count, count
	}
	obj := sf.obj(id)
	v = sf.plain(obj, s, "a loop variable")
	if sf.t.sysAssigned[obj] { // also by the = of the range
		return count, v
	}
	return v, v
}

// kind gives the synchronization primitive represented by a handle.
func (sf *sysFunc) kind(ty types.Type) string {
	if ty == nil {
		return ""
	}
	ty = types.Unalias(ty)
	if p, ok := ty.(*types.Pointer); ok {
		ty = types.Unalias(p.Elem())
	}
	if _, ok := ty.Underlying().(*types.Chan); ok {
		return "chan"
	}
	if n, ok := ty.(*types.Named); ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "sync" {
		switch n.Obj().Name() {
		case "WaitGroup":
			return "wg"
		case "Mutex":
			return "mutex"
		case "RWMutex":
			return "rwmutex"
		}
	}
	return ""
}

// lockValue gives the name of the type, with its article, if it is a
// WaitGroup, a Mutex or an RWMutex and not a pointer to one, and "" if not. A
// copy of such a value is another primitive in Go, and the same one in the
// model: so each copy is an error.
func (sf *sysFunc) lockValue(ty types.Type) string {
	if ty == nil {
		return ""
	}
	if _, ptr := types.Unalias(ty).(*types.Pointer); ptr {
		return ""
	}
	return map[string]string{"wg": "a WaitGroup", "mutex": "a Mutex", "rwmutex": "an RWMutex"}[sf.kind(ty)]
}

// pointerMoves says that the expression is or goes through a pointer variable
// that the function assigns after its declaration.
func (sf *sysFunc) pointerMoves(e ast.Expr) bool {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		obj := sf.t.info.Uses[e]
		if obj == nil {
			return false
		}
		_, ptr := types.Unalias(obj.Type()).(*types.Pointer)
		return ptr && sf.t.sysAssigned[obj]
	case *ast.SelectorExpr:
		return sf.pointerMoves(e.X)
	case *ast.StarExpr:
		return sf.pointerMoves(e.X)
	case *ast.UnaryExpr:
		return sf.pointerMoves(e.X)
	}
	return false
}

func (sf *sysFunc) makeSync(at ast.Node, kind string, dst int) {
	switch kind {
	case "wg":
		sf.emit(at, fmt.Sprintf(".makeWG %d", dst))
	case "mutex":
		sf.emit(at, fmt.Sprintf(".makeMutex %d", dst))
	case "rwmutex":
		sf.emit(at, fmt.Sprintf(".makeRWMutex %d", dst))
	}
}

func rwMutexOp(method string) string {
	switch method {
	case "Lock":
		return "rwLock"
	case "Unlock":
		return "rwUnlock"
	case "RLock":
		return "rlock"
	case "RUnlock":
		return "runlock"
	default:
		return ""
	}
}

func (sf *sysFunc) deferRWMutex(s *ast.DeferStmt, sel *ast.SelectorExpr, op string) {
	receiver, active := sf.tmp(), sf.tmp()
	sf.emit(s, fmt.Sprintf(".assign %d %s", receiver, sf.expr(sel.X)))
	sf.emit(s, fmt.Sprintf(".assign %d (.lit 1)", active))
	sf.defers = append(sf.defers, sysDefer{
		code:  []string{fmt.Sprintf(".%s (.var %d)", op, receiver)},
		guard: fmt.Sprintf("(.var %d)", active),
	})
}

func (sf *sysFunc) varOf(e ast.Expr) types.Object {
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok {
		sf.errorf(e, "an assignment target other than a local variable")
		return nil
	}
	if obj := sf.t.info.Defs[id]; obj != nil {
		return obj
	}
	return sf.t.info.Uses[id]
}

func (sf *sysFunc) assignStmt(s *ast.AssignStmt) {
	// v, ok := <-ch
	if len(s.Lhs) == 2 && len(s.Rhs) == 1 {
		if u, ok := ast.Unparen(s.Rhs[0]).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
			d, flush := sf.dsts(s.Lhs, s)
			sf.emit(s, fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), d[0], d[1]))
			sf.recvZero(u.X, d[0], d[1], s)
			flush()
			return
		}
		// v, ok := m[k]
		if ix, ok := ast.Unparen(s.Rhs[0]).(*ast.IndexExpr); ok {
			if m, ok := sf.t.info.Types[ix.X].Type.Underlying().(*types.Map); ok && sysVal(m) {
				sf.copyCheck(ix)
				mv, k := sf.tmp(), sf.tmp()
				sf.emit(s, fmt.Sprintf(".assign %d %s", mv, sf.expr(ix.X)))
				sf.emit(s, fmt.Sprintf(".assign %d %s", k, sf.expr(ix.Index)))
				d, flush := sf.dsts(s.Lhs, s)
				sf.emit(s, fmt.Sprintf(".assign %d (.mapGet (.var %d) (.var %d) %s)", d[0], mv, k, sf.zero(m.Elem())))
				sf.emit(s, fmt.Sprintf(".assign %d (.mapHas (.var %d) (.var %d))", d[1], mv, k))
				flush()
				return
			}
		}
	}
	// a, b := f(x) and a = f(x), for a function f of the system.
	if len(s.Rhs) == 1 && sf.callee(s.Rhs[0]) != nil && (s.Tok == token.DEFINE || s.Tok == token.ASSIGN) {
		if len(s.Lhs) == 1 {
			d, flush := sf.dst(s.Lhs[0], s)
			sf.call(s.Rhs[0], []int{d}, s)
			flush()
			return
		}
		d, flush := sf.dsts(s.Lhs, s)
		sf.call(s.Rhs[0], d, s)
		flush()
		return
	}
	if len(s.Lhs) != len(s.Rhs) {
		// ctx, cancel := context.WithCancel(parent)
		if c, ok := ast.Unparen(s.Rhs[0]).(*ast.CallExpr); ok && sf.libraryCall(c) {
			return
		}
		sf.errorf(s, "this assignment")
		return
	}
	switch s.Tok {
	case token.DEFINE, token.ASSIGN:
		if len(s.Lhs) > 1 {
			// Go computes all the values first, and then assigns them: in
			// x, y = y, x the second value is the x of before (issue #259).
			var tmps []int
			// The indexes of the left side are first of all.
			places := sf.targets(s.Lhs, s)
			for i, r := range s.Rhs {
				if name := sf.lockValue(sf.t.info.Types[r].Type); name != "" {
					sf.errorf(r, "a copy of "+name+" (use a pointer)")
					return
				}
				if flatType(sf.t.info.Types[r].Type) {
					sf.errorf(s, "an assignment of more than one variable with a struct")
					return
				}
				// x[i], x[j] = x[j], x[i] moves the values: no copy stays.
				blank := false
				if id, ok := ast.Unparen(s.Lhs[i]).(*ast.Ident); ok && id.Name == "_" {
					blank = true
				}
				if sysHasRef(sf.t.info.Types[r].Type) && !sf.owned(r) && !blank {
					sf.errorf(r, "a copy of a slice or a map in an assignment of more than one variable")
				}
				sf.paramCheck(s.Lhs[i], s)
				tmp := sf.tmp()
				sf.assignTo(tmp, r, s)
				tmps = append(tmps, tmp)
			}
			for i, l := range s.Lhs {
				if id, ok := ast.Unparen(l).(*ast.Ident); ok && id.Name == "_" {
					continue
				}
				if p := places[i]; p != nil {
					sf.write(p, fmt.Sprintf("(.var %d)", tmps[i]), s)
					continue
				}
				slot, flush := sf.dst(l, s)
				sf.emit(s, fmt.Sprintf(".assign %d (.var %d)", slot, tmps[i]))
				flush()
			}
			return
		}
		if id, ok := ast.Unparen(s.Lhs[0]).(*ast.Ident); ok && id.Name == "_" {
			sf.discard(s.Rhs[0], s)
			return
		}
		sf.assign(s.Lhs[0], s.Rhs[0], s)
	default:
		op := map[token.Token]string{token.ADD_ASSIGN: ".add", token.SUB_ASSIGN: ".sub", token.MUL_ASSIGN: ".mul"}[s.Tok]
		if op == "" {
			sf.errorf(s, "the operator "+s.Tok.String())
			return
		}
		next := func(old, rhs string) string {
			return sysWrap(sf.t.info.TypeOf(s.Lhs[0]), "("+op+" "+old+" "+rhs+")")
		}
		if !sysIntBool(sf.t.info.Types[s.Lhs[0]].Type) {
			// The model has a number for a string (issue #1023).
			sf.errorf(s, "the operator "+s.Tok.String()+" for a value that is not an integer")
			return
		}
		if a, ok := sf.addr(s.Lhs[0]); ok {
			// A read and then a write: two steps, as in Go.
			old := sf.load(s, a)
			sf.emit(s, fmt.Sprintf(".store %s %s false", a, next(old, sf.expr(s.Rhs[0]))))
			return
		}
		if p, ok := sf.placeOf(s.Lhs[0]); ok && len(p.steps) > 0 {
			rhs := sf.expr(s.Rhs[0])
			sf.writePlace(p, sf.rootValue(p, s), func(old string) string { return next(old, rhs) }, s)
			return
		}
		obj := sf.varOf(s.Lhs[0])
		if obj == nil {
			return
		}
		v := sf.local(obj)
		sf.emit(s, fmt.Sprintf(".assign %d %s", v, next(fmt.Sprintf("(.var %d)", v), sf.expr(s.Rhs[0]))))
	}
}

// discard translates _ = e: Go computes e, so it can wait, panic, and read
// and write shared memory (issue #950).
func (sf *sysFunc) discard(e ast.Expr, at ast.Node) {
	ty := sf.t.info.Types[e].Type
	if name := sf.lockValue(ty); name != "" {
		sf.errorf(e, "a copy of "+name+" (use a pointer)")
		return
	}
	if flatType(ty) {
		if _, _, ok := sf.tupleOf(e); ok {
			return // a pointer variable of the goroutine, or an address
		}
	}
	sf.assignTo(sf.tmp(), e, at)
}

// assignTo gives the value of e to the local dst, where e can make a
// channel, receive, or call a function of the system.
func (sf *sysFunc) assignTo(dst int, e ast.Expr, at ast.Node) {
	t := sf.t
	e = ast.Unparen(e)
	switch k := sf.kind(t.info.Types[e].Type); k {
	case "wg", "mutex", "rwmutex":
		if sf.newLock(e) {
			sf.makeSync(at, k, dst)
			return
		}
	}
	if c, ok := e.(*ast.CallExpr); ok {
		if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "make" {
				// A receive from a closed channel gives the zero value, and
				// the zero value of the model, 0, is not a nil channel or
				// a nil pointer (issue #185).
				if _, ok := t.info.Types[c].Type.Underlying().(*types.Chan); !ok {
					// make of a slice or a map.
					sf.emit(at, fmt.Sprintf(".assign %d %s", dst, sf.expr(e)))
					return
				}
				if ch, ok := t.info.Types[c].Type.Underlying().(*types.Chan); ok && flatType(ch.Elem()) {
					// A pointer to a struct is more than one value.
					sf.errorf(c, "a channel of pointers to structs, or of structs with a lock in them")
					return
				}
				if ch, ok := t.info.Types[c].Type.Underlying().(*types.Chan); ok && sf.kind(ch.Elem()) != "" {
					sf.errorf(c, "a channel of channels or synchronization primitives")
					return
				}
				capacity := int64(0)
				if len(c.Args) == 2 {
					v := t.info.Types[c.Args[1]].Value
					if v == nil {
						sf.errorf(c, "a channel capacity that is not a constant")
						return
					}
					capacity, _ = constant.Int64Val(v)
				}
				sf.emit(at, fmt.Sprintf(".makeChan %d %d", dst, capacity))
				return
			}
		}
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.ARROW {
		okv := sf.tmp()
		sf.emit(at, fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), dst, okv))
		sf.recvZero(u.X, dst, okv, at)
		return
	}
	if sf.callee(e) != nil {
		sf.call(e, []int{dst}, at)
		return
	}
	sf.emit(at, fmt.Sprintf(".assign %d %s", dst, sf.expr(e)))
}

// newLock recognizes the zero value of a wait group or a lock and its two
// allocation forms.
func (sf *sysFunc) newLock(e ast.Expr) bool {
	switch e := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		return len(e.Elts) == 0
	case *ast.UnaryExpr:
		_, lit := ast.Unparen(e.X).(*ast.CompositeLit)
		return e.Op == token.AND && lit && sf.newLock(e.X)
	case *ast.CallExpr:
		return sf.newOfType(e)
	}
	return false
}

// newOfType says that the call is new(T) for a type T: a pointer to a zero
// value. From Go 1.26, new(x) for a value x is a pointer to a copy of x.
func (sf *sysFunc) newOfType(c *ast.CallExpr) bool {
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok || len(c.Args) != 1 {
		return false
	}
	b, ok := sf.t.info.Uses[id].(*types.Builtin)
	return ok && b.Name() == "new" && sf.t.info.Types[c.Args[0]].IsType()
}

// nilOf gives the nil of a type: the nil channel is -1 and the nil pointer
// is 0 (the address of no cell).
func (sf *sysFunc) nilOf(ty types.Type, at ast.Node) string {
	if _, ok := ty.Underlying().(*types.Chan); ok {
		return "(.lit (-1))"
	}
	if p, ok := ty.(*types.Pointer); ok && (sysIntBool(p.Elem()) || sysAtomic(p.Elem())) {
		return "(.lit 0)"
	}
	if sysVal(ty) {
		switch ty.Underlying().(type) {
		case *types.Slice:
			return ".nil"
		case *types.Map:
			return "(.lit 0)"
		}
	}
	sf.errorf(at, "this nil (only a nil channel, slice or map, and a nil pointer to an integer or a boolean, in an assignment or a comparison)")
	return "(.lit 0)"
}

// callStmt translates a call statement: close, panic, <-ch, and the methods of
// sync.WaitGroup, sync.Mutex and sync.RWMutex.
func (sf *sysFunc) callStmt(e ast.Expr, at ast.Node) {
	t := sf.t
	if u, ok := ast.Unparen(e).(*ast.UnaryExpr); ok && u.Op == token.ARROW {
		sf.emit(at, fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), sf.tmp(), sf.tmp()))
		return
	}
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		sf.errorf(at, "this statement")
		return
	}
	if sf.callee(c) != nil {
		sf.call(c, nil, at)
		return
	}
	if _, ok := sf.atomicCall(c); ok {
		return
	}
	switch fn := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		if b, ok := t.info.Uses[fn].(*types.Builtin); ok && b.Name() == "close" {
			sf.emit(at, fmt.Sprintf(".close %s", sf.expr(c.Args[0])))
			return
		}
		if b, ok := t.info.Uses[fn].(*types.Builtin); ok && b.Name() == "panic" {
			// The value of the panic is not in the model.
			sf.emit(at, ".panic")
			return
		}
		if b, ok := t.info.Uses[fn].(*types.Builtin); ok && b.Name() == "delete" {
			if p, ok := sf.placeOf(c.Args[0]); ok {
				if t.inMapEntry(c.Args[0]) {
					// Go does nothing if the entry is missing, and the
					// write back would add it.
					sf.errorf(at, "delete from a map in an entry of a map")
					return
				}
				k := sf.expr(c.Args[1])
				sf.writePlace(p, sf.rootValue(p, at), func(old string) string { return "(.mapDel " + old + " " + k + ")" }, at)
				return
			}
		}
	case *ast.SelectorExpr:
		kind := sf.kind(t.info.Types[fn.X].Type)
		if kind == "" {
			break // libraryCall has the error
		}
		recv := sf.expr(fn.X)
		if op := rwMutexOp(fn.Sel.Name); kind == "rwmutex" && op != "" {
			sf.emit(at, fmt.Sprintf(".%s %s", op, recv))
			return
		}
		switch kind + "." + fn.Sel.Name {
		case "wg.Add":
			sf.emit(at, fmt.Sprintf(".wgAdd %s %s", recv, sf.expr(c.Args[0])))
			return
		case "wg.Done":
			sf.emit(at, fmt.Sprintf(".wgAdd %s (.lit (-1))", recv))
			return
		case "wg.Wait":
			sf.emit(at, fmt.Sprintf(".wgWait %s", recv))
			return
		case "mutex.Lock":
			sf.emit(at, fmt.Sprintf(".lock %s", recv))
			return
		case "mutex.Unlock":
			sf.emit(at, fmt.Sprintf(".unlock %s", recv))
			return
		}
	}
	if sf.libraryCall(c) {
		return
	}
	sf.errorf(at, "a call other than go, close, panic, delete, a function of the package and the methods of sync.WaitGroup, sync.Mutex, sync.RWMutex and the atomic types")
}

// expr translates an expression to a Conc.Expr. A condition is 1 or 0.
func (sf *sysFunc) expr(e ast.Expr) string {
	t := sf.t
	tv := t.info.Types[e]
	if tv.Value != nil {
		if c := t.sysConst(tv.Value); c != "" {
			return c
		}
	}
	if tv.IsNil() {
		return sf.nilOf(tv.Type, e)
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		if sf.callee(e) != nil {
			sf.errorf(e, "a call in an expression (give its result to a variable first: v := f(x))")
			return "(.lit 0)"
		}
		if r, ok := sf.atomicCall(e); ok {
			return r
		}
		if !sf.cloneCall(e) && sf.libraryCall(e) {
			return "(.lit 0)"
		}
	case *ast.Ident:
		obj := t.info.Uses[e]
		if i, ok := sf.locals[obj]; ok {
			switch {
			case sf.flat(obj):
				sf.errorf(e, "the struct "+e.Name+" as a value (it has a lock in it, or the program shares it)")
				return "(.lit 0)"
			case sf.isCell(obj) && sysAtomic(obj.Type()):
				sf.errorf(e, "the atomic value "+e.Name+" as a value (use its Load method)")
				return "(.lit 0)"
			case sf.isCell(obj):
				return sf.load(e, fmt.Sprintf("(.var %d)", i))
			}
			return fmt.Sprintf("(.var %d)", i)
		}
		sf.errorf(e, "the name "+e.Name)
		return "(.lit 0)"
	case *ast.StarExpr:
		if a, ok := sf.addr(e); ok {
			return sf.load(e, a)
		}
	case *ast.SelectorExpr:
		if slot, ft, kind, ok := sf.field(e); ok {
			switch {
			case kind == "handle":
				return fmt.Sprintf("(.var %d)", slot)
			case kind == "cell" && !sysAtomic(ft):
				return sf.load(e, fmt.Sprintf("(.var %d)", slot))
			case kind == "cell":
				sf.errorf(e, "the atomic value "+e.Sel.Name+" as a value (use its Load method)")
				return "(.lit 0)"
			}
		}
	case *ast.UnaryExpr:
		switch e.Op {
		case token.AND:
			// &x: the address of the cell of x.
			if a, ok := sf.addr(e.X); ok {
				return a
			}
			// &wg: the handle of a wait group or lock.
			if k := sf.kind(t.info.Types[e.X].Type); k != "wg" && k != "mutex" && k != "rwmutex" {
				sf.errorf(e, "& of this expression")
				return "(.lit 0)"
			}
			return sf.expr(e.X)
		case token.NOT:
			return "(.not " + sf.expr(e.X) + ")"
		case token.SUB:
			return sysWrap(tv.Type, "(.sub (.lit 0) "+sf.expr(e.X)+")")
		}
	case *ast.BinaryExpr:
		var x string
		if t.info.Types[e.X].IsNil() && !t.info.Types[e.Y].IsNil() {
			x = sf.nilOf(t.info.Types[e.Y].Type, e.X) // nil == y
		} else {
			x = sf.expr(e.X)
		}
		if e.Op == token.LAND || e.Op == token.LOR {
			// Go computes the right side only if the left side does not
			// give the result. With a read of shared memory on the right
			// side, the model must do the same: res is the left side, and a
			// jump goes over the right side if that is the result.
			locals := sf.nlocals
			res, end := sf.tmp(), sf.newLabel()
			at := sf.emit(e, fmt.Sprintf(".assign %d (.not (.not %s))", res, x))
			skip := fmt.Sprintf("(.var %d)", res)
			if e.Op == token.LOR {
				skip = "(.not " + skip + ")"
			}
			sf.jz(e, skip, end)
			before, fixups := len(sf.code), len(sf.fixups)
			y := sf.expr(e.Y)
			if len(sf.code) != before {
				sf.emit(e, fmt.Sprintf(".assign %d (.not (.not %s))", res, y))
				sf.setLabel(end)
				return fmt.Sprintf("(.var %d)", res)
			}
			// No read on the right side: one expression, as before.
			sf.code, sf.pos, sf.fixups = sf.code[:at], sf.pos[:at], sf.fixups[:fixups-1]
			sf.nlocals = locals
			if e.Op == token.LAND {
				return "(.mul (.not (.not " + x + ")) (.not (.not " + y + ")))"
			}
			return "(.not (.mul (.not " + x + ") (.not " + y + ")))"
		}
		var y string
		if t.info.Types[e.Y].IsNil() && !t.info.Types[e.X].IsNil() {
			y = sf.nilOf(t.info.Types[e.X].Type, e.Y) // x == nil: the nil of the type of x
		} else {
			y = sf.expr(e.Y)
		}
		if !sf.operands(e, t.info) {
			return "(.lit 0)"
		}
		switch e.Op {
		case token.ADD:
			return sysWrap(tv.Type, "(.add "+x+" "+y+")")
		case token.SUB:
			return sysWrap(tv.Type, "(.sub "+x+" "+y+")")
		case token.MUL:
			return sysWrap(tv.Type, "(.mul "+x+" "+y+")")
		case token.LSS:
			return "(.lt " + x + " " + y + ")"
		case token.LEQ:
			return "(.le " + x + " " + y + ")"
		case token.GTR:
			return "(.lt " + y + " " + x + ")"
		case token.GEQ:
			return "(.le " + y + " " + x + ")"
		case token.EQL:
			return "(.eq " + x + " " + y + ")"
		case token.NEQ:
			return "(.not (.eq " + x + " " + y + "))"
		}
	}
	if r, ok := sf.valueExpr(ast.Unparen(e)); ok {
		return r
	}
	sf.errorf(e, "this expression")
	sf.insideExpr(e)
	return "(.lit 0)"
}
