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
	"strings"
)

// A function with //lean:system in its doc comment starts a concurrent
// program. It and the functions that it starts with `go` (and that those
// start) become a Go2Lean.Conc.Sys: one list of instructions for each
// function. The proof stub proves with the Lean kernel that no reachable
// state is deadlocked or panicked (see lean/Go2Lean/Conc.lean).
//
// The goroutines share no memory: they communicate with channels, and
// synchronize with sync.WaitGroup and sync.Mutex. So there are no data races.
// Values are integers and booleans.

// sysFunc is the translation of one function of a system.
type sysFunc struct {
	fd      *ast.FuncDecl
	fid     int
	index   map[*ast.FuncDecl]int // the number of each function of the system
	code    []string              // Lean Instr terms
	pos     []string
	locals  map[types.Object]int
	nlocals int
	loops   []loopLabels
	defers  [][]string // instructions of the deferred calls
	t       *translator
	fixups  []fixup
	labelAt map[int]int
	nextLbl int
}

// loopLabels are the targets of break and continue in a loop. A select has
// a target for break only (cont is 0): continue is for the loop around it.
type loopLabels struct{ brk, cont int }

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

// sysCallees gives the functions of the package that fd starts with go or
// calls, in the order of the code.
func (t *translator) sysCallees(fd *ast.FuncDecl, byObj map[types.Object]*ast.FuncDecl) []*ast.FuncDecl {
	var out []*ast.FuncDecl
	if fd.Body == nil {
		return nil
	}
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok {
			if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
				if callee, ok := byObj[t.info.Uses[id]]; ok && callee.Recv == nil {
					out = append(out, callee)
				}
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
							if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
								if callee, ok := byObj[t.info.Uses[id]]; ok {
									calls[fd] = append(calls[fd], callee)
								}
							}
						}
						return true
					})
				}
				return false
			case *ast.CallExpr:
				if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
					if callee, ok := byObj[t.info.Uses[id]]; ok {
						calls[fd] = append(calls[fd], callee)
					}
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
	t.sysRecursion(order, byObj)
	if sig := t.info.Defs[entry.Name].Type().(*types.Signature); sig.Params().Len() > 0 || sig.Results().Len() > 0 {
		t.unsupported(entry, "a //lean:system function with parameters or results")
	}

	var parts []string
	var invs []sysInvariant
	for _, fd := range order {
		sf := &sysFunc{fd: fd, fid: index[fd], locals: map[types.Object]int{}, t: t, labelAt: map[int]int{}}
		if fd == entry {
			invs = sf.invariants()
		}
		sf.compile(index)
		parts = append(parts, sf.lean())
	}
	name := leanName(entry.Name.Name)
	var b strings.Builder
	pos := t.fset.Position(entry.Pos())
	fmt.Fprintf(&b, "/-- The concurrent program that `%s` starts (%s:%d): a state machine. -/\n",
		entry.Name.Name, filepath.Base(pos.Filename), pos.Line)
	fmt.Fprintf(&b, "def %s.system : Conc.Sys := { main := 0, funcs := [\n%s] }\n", name, strings.Join(parts, ",\n"))
	for i, inv := range invs {
		fmt.Fprintf(&b, "\n/-- `//lean:always %s` (%s): a condition over the states of `%s.system`. -/\n",
			docText(inv.text), inv.pos, name)
		fmt.Fprintf(&b, "def %s.invariant_%d : Conc.SExpr :=\n  %s\n", name, i+1, inv.lean)
		t.always = append(t.always, Always{System: name, N: i + 1, Text: inv.text})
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
// (integers, booleans and channels), with len(ch) and cap(ch).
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
		e, err := parser.ParseExpr(d.text)
		if err != nil {
			msg := err.Error()
			if el, ok := err.(scanner.ErrorList); ok && len(el) > 0 {
				msg = el[0].Msg
			}
			t.errorf(d.pos, "//lean:always: %s", msg)
			continue
		}
		info := &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Uses: map[*ast.Ident]types.Object{}}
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
		lean := sf.stateExpr(e, info, d)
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
		switch tv.Value.Kind() {
		case constant.Bool:
			if constant.BoolVal(tv.Value) {
				return "(.lit 1)"
			}
			return "(.lit 0)"
		case constant.Int:
			v := tv.Value.ExactString()
			if strings.HasPrefix(v, "-") {
				v = "(" + v + ")"
			}
			return "(.lit " + v + ")"
		}
		return bad("a constant that is not an integer or a boolean")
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
		i, ok := local(e)
		if !ok {
			return bad("the name " + e.Name + " (not a variable of the function)")
		}
		if b, ok := tv.Type.Underlying().(*types.Basic); !ok || b.Info()&(types.IsInteger|types.IsBoolean) == 0 {
			return bad("the variable " + e.Name + " of type " + tv.Type.String() + " (use len or cap of a channel)")
		}
		return fmt.Sprintf("(.var %d)", i)
	case *ast.CallExpr:
		if id, ok := ast.Unparen(e.Fun).(*ast.Ident); ok && len(e.Args) == 1 {
			if b, ok := info.Uses[id].(*types.Builtin); ok && (b.Name() == "len" || b.Name() == "cap") {
				arg, ok := ast.Unparen(e.Args[0]).(*ast.Ident)
				if ok && sf.kind(info.Types[arg].Type) == "chan" {
					if i, ok := local(arg); ok {
						return fmt.Sprintf("(.chan%s (.var %d))", strings.ToUpper(b.Name()[:1])+b.Name()[1:], i)
					}
				}
				return bad(b.Name() + " of something other than a channel variable of the function")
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
			if _, ok := info.Types[e.X].Type.Underlying().(*types.Basic); !ok {
				return bad("a comparison of " + info.Types[e.X].Type.String())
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

func (sf *sysFunc) local(obj types.Object) int {
	if i, ok := sf.locals[obj]; ok {
		return i
	}
	i := sf.nlocals
	sf.locals[obj] = i
	sf.nlocals++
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
	sig := sf.t.info.Defs[sf.fd.Name].Type().(*types.Signature)
	for i := 0; i < sig.Params().Len(); i++ {
		sf.local(sig.Params().At(i))
	}
	for i := 0; i < sig.Results().Len(); i++ {
		if r := sig.Results().At(i); r.Name() != "" && r.Name() != "_" {
			sf.local(r)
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
// deferred calls of the model (the methods of sync.WaitGroup and sync.Mutex)
// do not change a variable, so the order makes no difference.
func (sf *sysFunc) ret(at token.Pos, vals []string) {
	n := &ast.Ident{NamePos: at}
	for i := len(sf.defers) - 1; i >= 0; i-- {
		for _, in := range sf.defers[i] {
			sf.emit(n, in)
		}
	}
	sf.emit(n, fmt.Sprintf(".ret [%s]", strings.Join(vals, ", ")))
}

// results gives the values of a return with no expressions: the named
// results of the function.
func (sf *sysFunc) results() []string {
	sig := sf.t.info.Defs[sf.fd.Name].Type().(*types.Signature)
	var vals []string
	for i := 0; i < sig.Results().Len(); i++ {
		vals = append(vals, fmt.Sprintf("(.var %d)", sf.local(sig.Results().At(i))))
	}
	return vals
}

func (sf *sysFunc) block(list []ast.Stmt, index map[*ast.FuncDecl]int) {
	for _, s := range list {
		sf.stmt(s, index)
	}
}

func (sf *sysFunc) stmt(s ast.Stmt, index map[*ast.FuncDecl]int) {
	t := sf.t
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
			for i, id := range vs.Names {
				obj := t.info.Defs[id]
				if obj == nil {
					continue
				}
				if i < len(vs.Values) {
					sf.assignTo(obj, vs.Values[i], s)
					continue
				}
				if _, ok := obj.Type().(*types.Pointer); ok && sf.kind(obj.Type()) != "" {
					// In Go the pointer is nil, and a call of its methods panics.
					sf.errorf(s, "a pointer to a sync.WaitGroup or a sync.Mutex with no value")
					sf.local(obj)
					continue
				}
				switch sf.kind(obj.Type()) {
				case "chan":
					// A nil channel (issue #185).
					sf.emit(s, fmt.Sprintf(".assign %d (.lit (-1))", sf.local(obj)))
				case "wg":
					sf.emit(s, fmt.Sprintf(".makeWG %d", sf.local(obj)))
				case "mutex":
					sf.emit(s, fmt.Sprintf(".makeMutex %d", sf.local(obj)))
				default:
					sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", sf.local(obj)))
				}
			}
		}
	case *ast.AssignStmt:
		sf.assignStmt(s)
	case *ast.IncDecStmt:
		obj := sf.varOf(s.X)
		if obj == nil {
			return
		}
		op := ".add"
		if s.Tok == token.DEC {
			op = ".sub"
		}
		v := sf.local(obj)
		sf.emit(s, fmt.Sprintf(".assign %d (%s (.var %d) (.lit 1))", v, op, v))
	case *ast.SendStmt:
		sf.emit(s, fmt.Sprintf(".send %s %s", sf.expr(s.Chan), sf.expr(s.Value)))
	case *ast.ExprStmt:
		sf.callStmt(s.X, s)
	case *ast.GoStmt:
		id, ok := ast.Unparen(s.Call.Fun).(*ast.Ident)
		var callee *ast.FuncDecl
		if ok {
			for fd := range index {
				if t.info.Defs[fd.Name] == t.info.Uses[id] {
					callee = fd
				}
			}
		}
		if callee == nil {
			sf.errorf(s, "go of something other than a function of the package")
			return
		}
		var args []string
		for _, a := range s.Call.Args {
			args = append(args, sf.expr(a))
		}
		sf.emit(s, fmt.Sprintf(".spawn %d [%s]", index[callee], strings.Join(args, ", ")))
	case *ast.DeferStmt:
		if sf.callee(s.Call) != nil {
			// Go computes the arguments at the defer; the model would
			// compute them at the return.
			sf.errorf(s, "defer of a function of the package")
			return
		}
		before := len(sf.code)
		saved := sf.code
		savedPos := sf.pos
		sf.callStmt(s.Call, s)
		instrs := append([]string{}, sf.code[before:]...)
		sf.code, sf.pos = saved[:before], savedPos[:before]
		sf.defers = append(sf.defers, instrs)
	case *ast.ReturnStmt:
		var vals []string
		if len(s.Results) == 0 {
			vals = sf.results()
		}
		for _, r := range s.Results {
			vals = append(vals, sf.expr(r))
		}
		if sig := t.info.Defs[sf.fd.Name].Type().(*types.Signature); len(vals) != sig.Results().Len() {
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
	}
	var cases []selCase
	dflt := 0 // the label of the default case
	var dfltBody []ast.Stmt
	recv := func(e ast.Expr, dst, ok int) (string, bool) {
		u, isRecv := ast.Unparen(e).(*ast.UnaryExpr)
		if !isRecv || u.Op != token.ARROW {
			return "", false
		}
		return fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), dst, ok), true
	}
	for _, c := range s.Body.List {
		cc := c.(*ast.CommClause)
		l := sf.newLabel()
		var lean string
		ok := true
		switch comm := cc.Comm.(type) {
		case nil:
			dflt, dfltBody = l, cc.Body
			continue
		case *ast.SendStmt:
			lean = fmt.Sprintf(".send %s %s", sf.expr(comm.Chan), sf.expr(comm.Value))
		case *ast.ExprStmt:
			lean, ok = recv(comm.X, sf.tmp(), sf.tmp())
		case *ast.AssignStmt:
			// v := <-ch, v, ok := <-ch, and the same with =.
			if len(comm.Rhs) != 1 || len(comm.Lhs) > 2 {
				ok = false
				break
			}
			dst := sf.target(comm.Lhs[0], comm.Tok)
			okv := sf.tmp()
			if len(comm.Lhs) == 2 {
				okv = sf.target(comm.Lhs[1], comm.Tok)
			}
			lean, ok = recv(comm.Rhs[0], dst, okv)
		default:
			ok = false
		}
		if !ok {
			sf.errorf(cc, "this case of a select")
			continue
		}
		cases = append(cases, selCase{lean: lean, label: l, body: cc.Body})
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
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return nil
	}
	for fd := range sf.index {
		if fd.Recv == nil && sf.t.info.Defs[fd.Name] == sf.t.info.Uses[id] {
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
	var args, ds []string
	for _, a := range c.Args {
		args = append(args, sf.expr(a))
	}
	for _, d := range dsts {
		ds = append(ds, fmt.Sprint(d))
	}
	sf.emit(at, fmt.Sprintf(".call %d [%s] [%s]", sf.index[fd], strings.Join(args, ", "), strings.Join(ds, ", ")))
}

func (sf *sysFunc) rangeStmt(s *ast.RangeStmt, index map[*ast.FuncDecl]int) {
	t := sf.t
	xt := t.info.Types[s.X].Type.Underlying()
	top, end := sf.newLabel(), sf.newLabel()
	switch xt.(type) {
	case *types.Chan:
		// for v := range ch: receive until the channel is closed and empty.
		dst := sf.tmp()
		if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
			dst = sf.local(t.info.Defs[id])
		}
		ok := sf.tmp()
		sf.setLabel(top)
		sf.emit(s, fmt.Sprintf(".recv %s %d %d", sf.expr(s.X), dst, ok))
		sf.jz(s, fmt.Sprintf("(.var %d)", ok), end)
	case *types.Basic:
		// for i := range n
		n := sf.tmp()
		sf.emit(s, fmt.Sprintf(".assign %d %s", n, sf.expr(s.X)))
		i := sf.tmp()
		if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
			i = sf.local(t.info.Defs[id])
		}
		sf.emit(s, fmt.Sprintf(".assign %d (.lit 0)", i))
		sf.setLabel(top)
		sf.jz(s, fmt.Sprintf("(.lt (.var %d) (.var %d))", i, n), end)
		cont := sf.newLabel()
		sf.loops = append(sf.loops, loopLabels{brk: end, cont: cont})
		sf.block(s.Body.List, index)
		sf.loops = sf.loops[:len(sf.loops)-1]
		sf.setLabel(cont)
		sf.emit(s, fmt.Sprintf(".assign %d (.add (.var %d) (.lit 1))", i, i))
		sf.jmp(s, top)
		sf.setLabel(end)
		return
	default:
		sf.errorf(s, "range over this type")
		return
	}
	sf.loops = append(sf.loops, loopLabels{brk: end, cont: top})
	sf.block(s.Body.List, index)
	sf.loops = sf.loops[:len(sf.loops)-1]
	sf.jmp(s, top)
	sf.setLabel(end)
}

// kind gives "chan", "wg", "mutex" or "" for a type.
func (sf *sysFunc) kind(ty types.Type) string {
	if p, ok := ty.(*types.Pointer); ok {
		ty = p.Elem()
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
		}
	}
	return ""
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
			dst, okv := sf.target(s.Lhs[0], s.Tok), sf.target(s.Lhs[1], s.Tok)
			sf.emit(s, fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), dst, okv))
			return
		}
	}
	// a, b := f(x) and a = f(x), for a function f of the system.
	if len(s.Rhs) == 1 && sf.callee(s.Rhs[0]) != nil && (s.Tok == token.DEFINE || s.Tok == token.ASSIGN) {
		var dsts []int
		for _, l := range s.Lhs {
			dsts = append(dsts, sf.target(l, s.Tok))
		}
		sf.call(s.Rhs[0], dsts, s)
		return
	}
	if len(s.Lhs) != len(s.Rhs) {
		sf.errorf(s, "this assignment")
		return
	}
	switch s.Tok {
	case token.DEFINE, token.ASSIGN:
		for i, l := range s.Lhs {
			if id, ok := ast.Unparen(l).(*ast.Ident); ok && id.Name == "_" {
				continue
			}
			if obj := sf.varOf(l); obj != nil {
				sf.assignTo(obj, s.Rhs[i], s)
			}
		}
	default:
		obj := sf.varOf(s.Lhs[0])
		if obj == nil {
			return
		}
		op := map[token.Token]string{token.ADD_ASSIGN: ".add", token.SUB_ASSIGN: ".sub", token.MUL_ASSIGN: ".mul"}[s.Tok]
		if op == "" {
			sf.errorf(s, "the operator "+s.Tok.String())
			return
		}
		v := sf.local(obj)
		sf.emit(s, fmt.Sprintf(".assign %d (%s (.var %d) %s)", v, op, v, sf.expr(s.Rhs[0])))
	}
}

func (sf *sysFunc) target(l ast.Expr, tok token.Token) int {
	id, ok := l.(*ast.Ident)
	if !ok {
		sf.errorf(l, "this assignment target")
		return 0
	}
	if id.Name == "_" {
		return sf.tmp()
	}
	obj := sf.t.info.Defs[id]
	if obj == nil {
		obj = sf.t.info.Uses[id]
	}
	return sf.local(obj)
}

// assignTo translates obj = e, where e can make a channel or receive.
func (sf *sysFunc) assignTo(obj types.Object, e ast.Expr, at ast.Node) {
	t := sf.t
	e = ast.Unparen(e)
	if c, ok := e.(*ast.CallExpr); ok {
		if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "make" {
				// A receive from a closed channel gives the zero value, and
				// the zero value of the model, 0, is not a nil channel or
				// a nil pointer (issue #185).
				if ch, ok := t.info.Types[c].Type.Underlying().(*types.Chan); ok && sf.kind(ch.Elem()) != "" {
					sf.errorf(c, "a channel of channels, or of pointers to a sync.WaitGroup or a sync.Mutex")
					sf.local(obj)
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
				sf.emit(at, fmt.Sprintf(".makeChan %d %d", sf.local(obj), capacity))
				return
			}
		}
	}
	if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.ARROW {
		sf.emit(at, fmt.Sprintf(".recv %s %d %d", sf.expr(u.X), sf.local(obj), sf.tmp()))
		return
	}
	if sf.callee(e) != nil {
		sf.call(e, []int{sf.local(obj)}, at)
		return
	}
	sf.emit(at, fmt.Sprintf(".assign %d %s", sf.local(obj), sf.expr(e)))
}

// callStmt translates a call statement: close, panic, <-ch, and the methods of
// sync.WaitGroup and sync.Mutex.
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
	case *ast.SelectorExpr:
		recv := sf.expr(fn.X)
		switch sf.kind(t.info.Types[fn.X].Type) + "." + fn.Sel.Name {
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
	sf.errorf(at, "a call other than go, close, panic, a function of the package and the methods of sync.WaitGroup and sync.Mutex")
}

// expr translates an expression to a Conc.Expr. A condition is 1 or 0.
func (sf *sysFunc) expr(e ast.Expr) string {
	t := sf.t
	tv := t.info.Types[e]
	if tv.Value != nil {
		switch tv.Value.Kind() {
		case constant.Bool:
			if constant.BoolVal(tv.Value) {
				return "(.lit 1)"
			}
			return "(.lit 0)"
		case constant.Int:
			v := tv.Value.ExactString()
			if strings.HasPrefix(v, "-") {
				v = "(" + v + ")"
			}
			return "(.lit " + v + ")"
		}
	}
	switch e := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		if sf.callee(e) != nil {
			sf.errorf(e, "a call in an expression (give its result to a variable first: v := f(x))")
			return "(.lit 0)"
		}
	case *ast.Ident:
		obj := t.info.Uses[e]
		if i, ok := sf.locals[obj]; ok {
			return fmt.Sprintf("(.var %d)", i)
		}
		sf.errorf(e, "the name "+e.Name)
		return "(.lit 0)"
	case *ast.UnaryExpr:
		switch e.Op {
		case token.AND:
			// &wg: the handle of the WaitGroup or Mutex.
			return sf.expr(e.X)
		case token.NOT:
			return "(.not " + sf.expr(e.X) + ")"
		case token.SUB:
			return "(.sub (.lit 0) " + sf.expr(e.X) + ")"
		}
	case *ast.BinaryExpr:
		x, y := sf.expr(e.X), sf.expr(e.Y)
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
	sf.errorf(e, "this expression")
	return "(.lit 0)"
}
