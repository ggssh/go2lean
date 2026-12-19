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
	index   int
	code    []string // Lean Instr terms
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

type loopLabels struct{ brk, cont int }

// fixup is a jump to a label that is set later.
type fixup struct {
	at    int
	label int
	kind  string // "jmp" or "jz"
	cond  string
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
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if g, ok := n.(*ast.GoStmt); ok {
				if id, ok := ast.Unparen(g.Call.Fun).(*ast.Ident); ok {
					if callee, ok := byObj[t.info.Uses[id]]; ok {
						visit(callee)
					}
				}
			}
			return true
		})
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
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if g, ok := n.(*ast.GoStmt); ok {
				if id, ok := ast.Unparen(g.Call.Fun).(*ast.Ident); ok {
					if callee, ok := byObj[t.info.Uses[id]]; ok {
						add(callee)
					}
				}
			}
			return true
		})
	}
	add(entry)
	if sig := t.info.Defs[entry.Name].Type().(*types.Signature); sig.Params().Len() > 0 || sig.Results().Len() > 0 {
		t.unsupported(entry, "a //lean:system function with parameters or results")
	}

	var parts []string
	var invs []sysInvariant
	for _, fd := range order {
		sf := &sysFunc{fd: fd, index: index[fd], locals: map[types.Object]int{}, t: t, labelAt: map[int]int{}}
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
	sf.fixups = append(sf.fixups, fixup{at: at, label: l, kind: "jmp"})
}

func (sf *sysFunc) jz(n ast.Node, cond string, l int) {
	at := sf.emit(n, "")
	sf.fixups = append(sf.fixups, fixup{at: at, label: l, kind: "jz", cond: cond})
}

func (sf *sysFunc) compile(index map[*ast.FuncDecl]int) {
	sig := sf.t.info.Defs[sf.fd.Name].Type().(*types.Signature)
	for i := 0; i < sig.Params().Len(); i++ {
		sf.local(sig.Params().At(i))
	}
	sf.block(sf.fd.Body.List, index)
	sf.ret(sf.fd.Body.Rbrace)
	for _, f := range sf.fixups {
		target := sf.labelAt[f.label]
		if f.kind == "jmp" {
			sf.code[f.at] = fmt.Sprintf(".jmp %d", target)
		} else {
			sf.code[f.at] = fmt.Sprintf(".jz %s %d", f.cond, target)
		}
	}
}

// ret runs the deferred calls, the last one first, and halts.
func (sf *sysFunc) ret(at token.Pos) {
	n := &ast.Ident{NamePos: at}
	for i := len(sf.defers) - 1; i >= 0; i-- {
		for _, in := range sf.defers[i] {
			sf.emit(n, in)
		}
	}
	sf.emit(n, ".halt")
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
		before := len(sf.code)
		saved := sf.code
		savedPos := sf.pos
		sf.callStmt(s.Call, s)
		instrs := append([]string{}, sf.code[before:]...)
		sf.code, sf.pos = saved[:before], savedPos[:before]
		sf.defers = append(sf.defers, instrs)
	case *ast.ReturnStmt:
		if len(s.Results) > 0 {
			sf.errorf(s, "return with values")
		}
		sf.ret(s.Pos())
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
		l := sf.loops[len(sf.loops)-1]
		switch s.Tok {
		case token.BREAK:
			sf.jmp(s, l.brk)
		case token.CONTINUE:
			sf.jmp(s, l.cont)
		default:
			sf.errorf(s, s.Tok.String())
		}
	default:
		sf.errorf(s, fmt.Sprintf("the statement %T", s))
	}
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
	sf.errorf(at, "a call other than go, close, panic and the methods of sync.WaitGroup and sync.Mutex")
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
