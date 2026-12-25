package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Where a //lean:trusted body keeps the memory of a parameter (issue #911), and
// what it does after it returns (issue #906).
//
// In the model a slice is a value, so go2lean must know which values share
// memory. It knows that a result of a trusted function can share the memory of
// a parameter (findResShares). But a body that puts the memory in another
// parameter, or in a variable of a package, makes two values share it and
// tells nobody. bodyFlow marks such a parameter with usedKeep: also if it does
// not know where the memory goes. keepsShared then says if there is a place
// that can have it.

// sink gives the use of a memory that the body puts in the memory of the value
// of the expression to. If that is new memory in a local variable, the variable
// takes the value and the body is followed from there. Else the place can be
// one that lives after the call.
func (b *bodyFlow) sink(to ast.Expr, st flowState, flow flowTo) memUse {
	return b.store(to, 0, st, flow)
}

// store is sink for a place that is at most depth pointers away from the
// variable. Further away the memory can be one that the body got from a
// parameter and put in the variable.
func (b *bodyFlow) store(place ast.Expr, depth int, st flowState, flow flowTo) memUse {
	t := b.t
	for {
		switch x := place.(type) {
		case *ast.ParenExpr:
			place = x.X
		case *ast.SelectorExpr:
			s := t.info.Selections[x]
			if s == nil || s.Kind() != types.FieldVal {
				return usedLost
			}
			if s.Indirect() {
				depth--
			}
			place = x.X
		case *ast.IndexExpr:
			if _, ok := t.typeOf(x.X).Underlying().(*types.Array); !ok {
				depth--
			}
			place = x.X
		case *ast.SliceExpr:
			place = x.X
		case *ast.StarExpr:
			depth--
			place = x.X
		case *ast.UnaryExpr:
			if x.Op != token.AND {
				return usedLost
			}
			depth++
			place = x.X
		case *ast.Ident:
			if v, ok := t.info.ObjectOf(x).(*types.Var); ok && depth >= 0 && b.isFresh(v) {
				flow(v, flowState{opaque: st.opaque, whole: st.whole})
				return 0
			}
			return usedLost
		default:
			return usedLost
		}
	}
}

// appendSink gives the use of the memory in the elements that the call c of
// append writes after the end of its first argument.
func (b *bodyFlow) appendSink(c *ast.CallExpr, st flowState, flow flowTo) memUse {
	if b.newValue(c.Args[0], nil) {
		return 0 // the result has it
	}
	return b.sink(c.Args[0], st, flow)
}

// isFresh tells if v is a local variable that holds only memory that the body
// made, or no memory: no other name has its memory, except one that takes it
// from v.
func (b *bodyFlow) isFresh(v *types.Var) bool {
	const yes, no = 1, 2
	if r := b.fresh[v]; r != 0 {
		return r == yes
	}
	b.fresh[v] = no // for a variable that takes a value from itself
	if isGlobalVar(v) || v.Pos() < b.fd.Pos() || v.Pos() >= b.fd.End() || slices.Contains(allParams(b.t.funcObj(b.fd).Type().(*types.Signature)), v) {
		return false
	}
	ok := true
	ast.Inspect(b.fd, func(n ast.Node) bool {
		var lhs, rhs []ast.Expr
		switch n := n.(type) {
		case *ast.AssignStmt:
			lhs, rhs = n.Lhs, n.Rhs
		case *ast.ValueSpec:
			for _, id := range n.Names {
				lhs = append(lhs, id)
			}
			if rhs = n.Values; len(rhs) == 0 {
				return true
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				ok = ok && (l == nil || !b.isPart(l, v) || !holdsVisible(v.Type()))
			}
			return true
		case *ast.TypeSwitchStmt:
			for _, cc := range n.Body.List {
				ok = ok && b.t.info.Implicits[cc] != v
			}
			return true
		case *ast.FuncLit:
			for _, f := range n.Type.Params.List {
				for _, id := range f.Names {
					ok = ok && b.t.info.Defs[id] != v // the caller of the literal gives it
				}
			}
			return true
		default:
			return true
		}
		for i, l := range lhs {
			if !b.isPart(l, v) {
				continue
			}
			r := rhs[0]
			if len(lhs) == len(rhs) {
				r = rhs[i]
			}
			ok = ok && b.newValue(r, v)
		}
		return true
	})
	// Another name of the variable, or a function that can put memory in it.
	for _, id := range b.uses[v] {
		ok = ok && b.keepsFresh(id)
	}
	if ok {
		b.fresh[v] = yes
	}
	return ok
}

// isPart tells if e is the variable v or a part of it, not through a pointer.
func (b *bodyFlow) isPart(e ast.Expr, v *types.Var) bool {
	for {
		switch x := ast.Unparen(e).(type) {
		case *ast.SelectorExpr:
			if s := b.t.info.Selections[x]; s == nil || s.Indirect() {
				return false
			}
			e = x.X
		case *ast.IndexExpr:
			if _, ok := b.t.typeOf(x.X).Underlying().(*types.Array); !ok {
				return false
			}
			e = x.X
		default:
			return b.isVar(e, v)
		}
	}
}

func (b *bodyFlow) isVar(e ast.Expr, v *types.Var) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && b.t.info.ObjectOf(id) == v
}

// keepsFresh tells if the use id of a local variable gives its address, or the
// memory in it, only to a function of the standard library or to one that gets
// no other memory.
func (b *bodyFlow) keepsFresh(id *ast.Ident) bool {
	var e ast.Expr = id
	for {
		switch p := b.parent[e].(type) {
		case *ast.ParenExpr:
			e = p
		case *ast.SelectorExpr:
			if s := b.t.info.Selections[p]; s == nil || s.Kind() != types.FieldVal {
				if c, ok := b.parent[p].(*ast.CallExpr); ok && c.Fun == p {
					return b.lonely(c, e)
				}
				return false
			}
			e = p
		case *ast.IndexExpr:
			if p.X != e {
				return true
			}
			e = p
		case *ast.StarExpr:
			e = p
		case *ast.UnaryExpr:
			if p.Op != token.AND {
				return true
			}
			c, ok := b.parent[p].(*ast.CallExpr)
			return ok && b.lonely(c, p)
		case *ast.CallExpr:
			return b.lonely(p, e)
		default:
			return true
		}
	}
}

// lonely tells if the call c cannot put the memory of another argument in e:
// it is a builtin or a conversion, a function of the standard library (sink
// follows the ones that keep an argument), or it gets no other memory.
func (b *bodyFlow) lonely(c *ast.CallExpr, e ast.Expr) bool {
	t := b.t
	if tv := t.info.Types[c.Fun]; tv.IsType() || tv.IsBuiltin() {
		return true
	}
	if fn := t.callee(c); fn != nil && fn.Pkg() != nil && fn.Pkg().Path() != "reflect" && fn.Pkg() != t.pkg && !t.isDep(fn.Pkg()) && !t.otherModule(fn.Pkg()) {
		return true
	}
	for _, a := range recvArgs(t, c) {
		if a != e && holdsVisible(t.typeOf(a)) {
			return false
		}
	}
	return t.callee(c) != nil
}

// newValue tells if the value of e has only new memory, or the memory of v.
func (b *bodyFlow) newValue(e ast.Expr, v *types.Var) bool {
	t := b.t
	if tv := t.info.Types[e]; tv.IsNil() || tv.Value != nil {
		return true
	}
	if tup, ok := t.typeOf(e).(*types.Tuple); !ok && !holdsVisible(t.typeOf(e)) || ok && !holdsVisible(tup) {
		return true
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		return b.newValue(x.X, v)
	case *ast.Ident:
		return v != nil && t.info.Uses[x] == v
	case *ast.SliceExpr:
		return b.newValue(x.X, v)
	case *ast.UnaryExpr:
		_, ok := ast.Unparen(x.X).(*ast.CompositeLit)
		return ok && x.Op == token.AND && b.newValue(x.X, v)
	case *ast.CompositeLit:
		for _, el := range x.Elts {
			if kv, ok := el.(*ast.KeyValueExpr); ok {
				if tv := t.info.Types[kv.Key]; tv.IsValue() && !b.newValue(kv.Key, v) {
					return false
				}
				el = kv.Value
			}
			if !b.newValue(el, v) {
				return false
			}
		}
		return true
	case *ast.CallExpr:
		tv := t.info.Types[x.Fun]
		if tv.IsBuiltin() {
			id := identOf(x.Fun)
			if id == nil {
				return false
			}
			switch id.Name {
			case "make", "new":
				return true
			case "append":
				// The elements are followed by their own uses (appendSink).
				return b.newValue(x.Args[0], v)
			}
			return false
		}
		if tv.IsType() {
			return b.newValue(x.Args[0], v)
		}
		fn := t.callee(x)
		if fn == nil || fn.Pkg() == nil || fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) || t.otherModule(fn.Pkg()) || t.keepsArgs(fn) || t.runsLater(fn) {
			return false
		}
		if fn.Type().(*types.Signature).Recv() != nil {
			return false
		}
		return !slices.ContainsFunc(x.Args, func(a ast.Expr) bool { return !b.newValue(a, nil) })
	}
	return false
}

// movesBack tells if the assignment p puts the memory that it reads at id back
// in the place where it was, so that no two places share it:
//
//	s.a = append(s.a, x)    s.a = s.a[1:]    l.head = l.head.next
//	l.head = &node{next: l.head}             a[i], a[j] = a[j], a[i]
func (b *bodyFlow) movesBack(p *ast.AssignStmt, id ast.Expr) bool {
	if len(p.Lhs) != len(p.Rhs) {
		return false
	}
	var ls, rs []string
	for i := range p.Lhs {
		if hasCall(b.t.info, p.Lhs[i]) {
			return false
		}
		ls, rs = append(ls, types.ExprString(p.Lhs[i])), append(rs, types.ExprString(p.Rhs[i]))
	}
	if len(ls) > 1 {
		if !b.permutes(p.Lhs) {
			return false
		}
		slices.Sort(ls)
		slices.Sort(rs)
		return slices.Equal(ls, rs) && len(slices.Compact(ls)) == len(rs)
	}
	place, val := ls[0], p.Rhs[0]
	if strings.HasPrefix(rs[0], place+".") && isFieldPath(val) {
		return true
	}
	// The value has the place one time, with id in it. In append(s[:i], s[j:]...)
	// it can have it again if the elements have no memory.
	var at ast.Expr
	n := 0
	ast.Inspect(val, func(x ast.Node) bool {
		if e, ok := x.(ast.Expr); ok && types.ExprString(e) == place {
			if n++; e.Pos() <= id.Pos() && id.End() <= e.End() {
				at = e
			}
			return false
		}
		return true
	})
	if at == nil || n > 1 && b.elemsHold(at) {
		return false
	}
	for e := ast.Node(at); e != ast.Node(val); e = b.parent[e] {
		switch up := b.parent[e].(type) {
		case *ast.ParenExpr:
		case *ast.CompositeLit, *ast.KeyValueExpr:
			if n > 1 {
				return false
			}
		case *ast.SliceExpr:
			if up.X != e {
				return false
			}
		case *ast.UnaryExpr:
			if up.Op != token.AND {
				return false
			}
		case *ast.CallExpr:
			if tv := b.t.info.Types[up.Fun]; !tv.IsType() && !isBuiltinCall(b.t.info, up, "append") {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// permutes tells if a permutation of the values of places leaves each memory
// in one place: the places are elements of one slice, or they are all in the
// memory of parameters. Else a place can be a local variable with memory that
// the caller has too: b.x, p.x = p.x, b.x.
func (b *bodyFlow) permutes(places []ast.Expr) bool {
	base := ""
	same := true
	for i, l := range places {
		x, ok := l.(*ast.IndexExpr)
		if !ok {
			same = false
			break
		}
		if s := types.ExprString(x.X); i == 0 {
			base = s
		} else if s != base {
			same = false
		}
	}
	return same || !slices.ContainsFunc(places, func(l ast.Expr) bool { return !b.inParam(l) || !b.t.throughPointer(l) })
}

func isFieldPath(e ast.Expr) bool {
	for {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			e = x.X
		case *ast.Ident:
			return true
		default:
			return false
		}
	}
}

// recvArgs gives the arguments of the call c, with the receiver first.
func recvArgs(t *translator, c *ast.CallExpr) []ast.Expr {
	if sel, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok && t.info.Selections[sel] != nil {
		return append([]ast.Expr{sel.X}, c.Args...)
	}
	return c.Args
}

// funcUse gives the use of the memory of the argument j of a call of the
// function value fun with n arguments, or with j < 0 of each argument.
func (b *bodyFlow) funcUse(fun ast.Expr, j, n int, st flowState, flow flowTo) memUse {
	t := b.t
	switch x := ast.Unparen(fun).(type) {
	case *ast.FuncLit:
		sig := t.typeOf(x).Underlying().(*types.Signature)
		if sig.Variadic() {
			return usedLost
		}
		k := 0
		for _, f := range x.Type.Params.List {
			for _, id := range f.Names {
				if v, ok := t.info.Defs[id].(*types.Var); ok && (j < 0 || k == j) && holdsVisible(v.Type()) {
					flow(v, flowState{opaque: st.opaque, whole: st.whole && j >= 0})
				}
				k++
			}
		}
		return 0
	case *ast.Ident, *ast.SelectorExpr, *ast.IndexExpr, *ast.IndexListExpr:
		id := identOf(x)
		if id == nil {
			break
		}
		if fn, ok := t.info.Uses[id].(*types.Func); ok && (fn.Pkg() == t.pkg || t.isDep(fn.Pkg())) && j < 0 {
			if recv := fn.Type().(*types.Signature).Recv(); recv != nil {
				break
			}
			use := memUse(0)
			for i := range allParams(fn.Origin().Type().(*types.Signature)) {
				use |= t.paramUse(fn, i)
			}
			if use != 0 {
				return use&usedLater | usedLost // the function has no other argument to look at
			}
			return 0
		}
		if v, ok := t.info.Uses[id].(*types.Var); ok {
			if _, ok := b.paramIndex(id); ok && !slices.ContainsFunc(b.uses[v], b.assigned) {
				// The translated code gives a function that keeps nothing.
				return usedWrite | usedGiven
			}
		}
	}
	return usedLost
}

// lateCode is code of the body that can run after the function returns.
type lateCode struct {
	from, to token.Pos
	store    bool // an assignment that gives a value to the library (outsidePlace)
}

// at adds to the use of the memory at e that code there can run later: it
// writes the memory after the function returns, or when another function calls
// a function literal that the body keeps.
func (b *bodyFlow) at(e ast.Expr, use memUse) memUse {
	when := b.whenRuns(e)
	if use&usedWrite != 0 {
		switch when {
		case runsLate:
			use |= usedLater
		case runsKept:
			use |= usedKeep
			if len(b.late) > 0 {
				use |= usedLater // a goroutine can get the literal from where it is
			}
		}
	}
	if when != runsNow && b.givesFunc() {
		use |= usedHidden // the literal reads the memory when the caller calls it
	}
	return use
}

// givesFunc tells if the function has a result with a function or an interface
// of the standard library in it.
func (b *bodyFlow) givesFunc() bool {
	res := b.t.funcObj(b.fd).Type().(*types.Signature).Results()
	return hiding(res, func() bool { return false })
}

// When the code at a place of the body runs.
const (
	runsNow  = iota // before the function returns
	runsKept        // in a function literal that the body keeps or gives away
	runsLate        // in a goroutine that can still run after the return
)

func (b *bodyFlow) whenRuns(n ast.Node) (when int) {
	for _, l := range b.late {
		if l.from <= n.Pos() && n.End() <= l.to {
			return runsLate
		}
	}
	for ; n != nil; n = b.parent[n] {
		if lit, ok := n.(*ast.FuncLit); ok {
			when = max(when, b.litRuns(lit))
		}
	}
	return when
}

// litRuns tells when the function literal lit runs.
func (b *bodyFlow) litRuns(lit *ast.FuncLit) int {
	if r, ok := b.escapes[lit]; ok {
		return r
	}
	b.escapes[lit] = runsNow // a literal that calls itself
	r := b.valueRuns(lit)
	b.escapes[lit] = r
	return r
}

// valueRuns tells when the function in e runs, for a function literal or a
// variable that has one.
func (b *bodyFlow) valueRuns(e ast.Expr) int {
	t := b.t
	up := b.parent[e]
	for {
		p, ok := up.(*ast.ParenExpr)
		if !ok {
			break
		}
		e, up = p, b.parent[p]
	}
	local := func(l ast.Expr) int {
		id, ok := l.(*ast.Ident)
		if !ok {
			return runsKept
		}
		if id.Name == "_" {
			return runsNow
		}
		v, ok := t.info.ObjectOf(id).(*types.Var)
		if !ok || isGlobalVar(v) || b.results[v] {
			return runsKept
		}
		when := runsNow
		for _, u := range b.uses[v] {
			if as, ok := b.parent[u].(*ast.AssignStmt); ok && slices.Contains(as.Lhs, ast.Expr(u)) {
				continue
			}
			when = max(when, b.valueRuns(u))
		}
		return when
	}
	switch p := up.(type) {
	case *ast.CallExpr:
		if ast.Unparen(p.Fun) == ast.Unparen(e) {
			return b.whenRuns(p)
		}
		fn := t.callee(p)
		if fn == nil || t.info.Types[p.Fun].IsType() {
			return runsKept
		}
		when := b.whenRuns(p)
		if fn.Pkg() == t.pkg || t.isDep(fn.Pkg()) {
			if !t.onlyCalls(fn, slices.Index(p.Args, e)) {
				return runsLate // it can start a goroutine
			}
			return when
		}
		if t.keepsArgs(fn) || hiding(fn.Type().(*types.Signature).Results(), func() bool { return false }) {
			return max(when, runsKept)
		}
		return when // findLate has the functions that run it later
	case *ast.AssignStmt:
		if i := slices.Index(p.Rhs, e); i >= 0 && len(p.Lhs) == len(p.Rhs) {
			return local(p.Lhs[i])
		}
	case *ast.ValueSpec:
		if i := slices.Index(p.Values, e); i >= 0 && len(p.Names) == len(p.Values) {
			return local(p.Names[i])
		}
	case *ast.BinaryExpr:
		return runsNow // f == nil
	}
	return runsKept
}

// onlyCalls tells if the function fn of the program only calls its parameter
// j (with no receiver), before it returns, itself or in another such function.
func (t *translator) onlyCalls(fn *types.Func, j int) bool {
	fn = fn.Origin()
	if j < 0 {
		return false
	}
	if t.isDep(fn.Pkg()) {
		only := t.depFactsOf(fn.Pkg()).onlyCalls[funcKey(fn)]
		return j < len(only) && only[j]
	}
	if t.callsOnly == nil {
		t.callsOnly = map[*types.Func][]bool{}
		flows := map[*types.Func]*bodyFlow{}
		t.eachFunc(func(fd *ast.FuncDecl, fn *types.Func) {
			sig := fn.Type().(*types.Signature)
			t.callsOnly[fn] = make([]bool, sig.Params().Len())
			if fd.Body == nil || sig.Variadic() {
				return
			}
			for k := range sig.Params().Len() {
				_, isFunc := sig.Params().At(k).Type().Underlying().(*types.Signature)
				t.callsOnly[fn][k] = isFunc
			}
			flows[fn] = t.newBodyFlow(fd)
		})
		// The greatest fixed point: a function that calls itself is no reason.
		for changed := true; changed; {
			changed = false
			for fn, b := range flows {
				b.escapes = map[*ast.FuncLit]int{}
				for k, only := range t.callsOnly[fn] {
					if !only {
						continue
					}
					for _, id := range b.uses[fn.Type().(*types.Signature).Params().At(k)] {
						if b.whenRuns(id) != runsNow || b.valueRuns(id) != runsNow {
							t.callsOnly[fn][k], changed = false, true
						}
					}
				}
			}
		}
	}
	return j < len(t.callsOnly[fn]) && t.callsOnly[fn][j]
}

// runsLater tells if the function fn of the standard library runs a function
// that it gets, or writes memory that it gets, after it returns.
func (t *translator) runsLater(fn *types.Func) bool {
	if fn == nil || fn.Pkg() == nil {
		return false
	}
	key := fn.Pkg().Path() + "." + funcKey(fn)
	if fn.Pkg().Path() == "flag" && fn.Type().(*types.Signature).Recv() == nil {
		return strings.HasSuffix(fn.Name(), "Var") || strings.HasSuffix(fn.Name(), "Func")
	}
	return slices.Contains([]string{"time.AfterFunc", "context.AfterFunc", "runtime.SetFinalizer", "runtime.AddCleanup",
		"net/http.Handle", "net/http.HandleFunc", "expvar.Publish", "log.SetOutput", "log/slog.SetDefault", "database/sql.Register",
		"sync.WaitGroup.Go", "golang.org/x/sync/errgroup.Group.Go", "golang.org/x/sync/errgroup.Group.TryGo"}, key)
}

// keepsArgs tells if the function fn of the standard library can keep an
// argument in the memory of another one, as the containers do.
func (t *translator) keepsArgs(fn *types.Func) bool {
	fn = fn.Origin()
	path := fn.Pkg().Path()
	key := path + "." + funcKey(fn)
	recv := fn.Type().(*types.Signature).Recv() != nil
	switch path {
	case "container/list", "container/ring", "container/heap", "reflect", "sync/atomic", "iter":
		return true
	case "flag", "net/http":
		return recv && (strings.HasSuffix(fn.Name(), "Var") || strings.HasSuffix(fn.Name(), "Func") || fn.Name() == "Handle")
	}
	return slices.Contains([]string{"sync.Pool.Put", "sync.Map.Store", "sync.Map.LoadOrStore", "sync.Map.Swap", "sync.Map.CompareAndSwap",
		"maps.Copy", "maps.Insert", "slices.Insert", "slices.Replace", "slices.AppendSeq", "bufio.Scanner.Buffer", "math/big.Int.SetBits",
		"text/template.Template.Funcs", "html/template.Template.Funcs"}, key)
}

// stdResults gives which results of the call c of a function of the standard
// library or of another module can hold the memory of its argument e. An error
// of the standard library has no memory of an argument that is not an
// interface: a method of the program that gives one keeps it (callsBack). An
// error of another module is not known, so it has it if a type of the program
// could hold it (errorHolds).
func (t *translator) stdResults(c *ast.CallExpr, fn *types.Func, e ast.Expr) (kinds memUse) {
	ty := t.typeOf(c)
	for i, n := 0, resultCount(ty); i < n; i++ {
		r := resultType(ty, i)
		if r == nil || !holdsVisible(r) {
			if r != nil && hiding(r, func() bool { return false }) {
				kinds |= usedHidden // a function
			}
			continue
		}
		if !isError(r) {
			kinds |= resultKinds(r)
			continue
		}
		switch {
		case t.otherModule(fn.Pkg()):
			if t.errorHolds(t.typeOf(e)) {
				kinds |= usedHidden
			}
		case fn.Pkg().Path() == "errors", t.holdsInterface(t.typeOf(e)), t.holdsError(t.typeOf(e)), t.givesError(c):
			kinds |= usedHidden
		}
	}
	return kinds
}

// givesError tells if a method of the program that the call c of the standard
// library can run gives memory of its receiver or of an argument in an error.
func (t *translator) givesError(c *ast.CallExpr) (found bool) {
	visit := func(m *types.Func) {
		res := m.Type().(*types.Signature).Results()
		if res.Len() == 0 || !isError(res.At(res.Len()-1).Type()) {
			return
		}
		for i := range allParams(m.Type().(*types.Signature)) {
			found = found || t.paramUse(m, i)&(usedHidden|usedKeep) != 0
		}
	}
	for _, a := range recvArgs(t, c) {
		t.dynMethods(t.typeOf(a), visit)
	}
	return found
}

// keepsShared tells where a trusted function with the signature sig can keep
// the memory of its parameter p so that another value of the translated code
// shares it, or gives "" if there is no such place.
func (t *translator) keepsShared(sig *types.Signature, p *types.Var) string {
	src := t.memPlaces(p.Type())
	for _, q := range allParams(sig) {
		if q == p {
			if src.selfShares() {
				return "another part of the parameter"
			}
			continue
		}
		if t.memPlaces(q.Type()).takes(src) {
			return "its parameter " + q.Name()
		}
	}
	for _, pkg := range append(t.programImports(), t.pkg) {
		for _, n := range pkg.Scope().Names() {
			v, ok := pkg.Scope().Lookup(n).(*types.Var)
			if !ok || isError(v.Type()) && !t.errorHolds(p.Type()) {
				continue
			}
			if t.memPlaces(types.NewPointer(v.Type())).takes(src) {
				return "the package-level variable " + types.ObjectString(v, func(p *types.Package) string { return p.Name() })[len("var "):]
			}
		}
	}
	return ""
}

// canStore tells if a function that gets a value of type to can put memory of a
// value of type from in its memory. With opaque it looks also in the types of
// other modules and in the interfaces of the standard library.
func (t *translator) canStore(to, from types.Type, opaque bool) bool {
	places := t.memPlaces(to)
	if !opaque {
		places.slots = slices.DeleteFunc(places.slots, func(s memSlot) bool { return s.outside })
	}
	return places.takes(t.memPlaces(from))
}

// memSlot is a place that can hold memory: a variable, a field or an element of
// type ty.
type memSlot struct {
	ty      types.Type
	many    bool // there can be more than one such place
	outside bool // in a type that the program does not declare, or in an interface of one
}

// memShape is what a value points to: its own type, and the places in the
// memory that it has.
type memShape struct {
	top   types.Type
	slots []memSlot
}

// memPlaces gives the places in the memory of a value of type ty.
func (t *translator) memPlaces(ty types.Type) memShape {
	shape := memShape{top: ty}
	// seen has the named types that walk went through, with its other arguments.
	// The second time there is more than one such place, and a third time gives
	// nothing new: the types of the library have too many paths to walk each one.
	type visit struct {
		ty                types.Type
		in, many, outside bool
	}
	seen := map[visit]bool{}
	// walk goes through a value of type ty. in is true if a function can
	// change the value: it is behind a pointer.
	var walk func(ty types.Type, in, many, outside bool)
	walk = func(ty types.Type, in, many, outside bool) {
		ty = types.Unalias(ty)
		if isHeapPtr(ty) || neverWritten(ty) || isContext(ty) {
			return
		}
		add := func() {
			if in {
				shape.slots = append(shape.slots, memSlot{ty, many, outside})
			}
		}
		if isTypeParam(ty) {
			in = true
			add()
			return
		}
		if n, ok := ty.(*types.Named); ok {
			outside = outside || n.Obj().Pkg() == nil || n.Obj().Pkg() != t.pkg && !t.isDep(n.Obj().Pkg())
			many = many || seen[visit{ty, in, false, outside}]
			if v := (visit{ty, in, many, outside}); seen[v] {
				return
			} else {
				seen[v] = true
			}
		}
		switch u := ty.Underlying().(type) {
		case *types.Basic:
			if u.Kind() == types.UnsafePointer || u.Kind() == types.Uintptr {
				in = true // what it points to is not known
				add()
			}
		case *types.Interface:
			in = true
			add()
		case *types.Signature:
			add() // the translated code makes no function that keeps an argument
		case *types.Pointer:
			add()
			walk(u.Elem(), true, many, outside)
		case *types.Slice:
			add()
			walk(u.Elem(), true, true, outside)
		case *types.Chan:
			add()
			walk(u.Elem(), true, true, outside)
		case *types.Map:
			add()
			walk(u.Key(), true, true, outside)
			walk(u.Elem(), true, true, outside)
		case *types.Array:
			walk(u.Elem(), in, true, outside)
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				walk(u.Field(i).Type(), in, many, outside)
			}
		}
	}
	walk(ty, false, false, false)
	return shape
}

func isContext(ty types.Type) bool {
	n, ok := ty.(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "context" && n.Obj().Name() == "Context"
}

// takes tells if a place of s can hold memory of a value with the shape src.
func (s memShape) takes(src memShape) bool {
	return slices.ContainsFunc(s.slots, func(to memSlot) bool {
		return pointsInto(to.ty, src.top) || slices.ContainsFunc(src.slots, func(from memSlot) bool { return pointsInto(to.ty, from.ty) })
	})
}

// selfShares tells if two places of the shape can hold the same memory.
func (s memShape) selfShares() bool {
	for i, to := range s.slots {
		if pointsInto(to.ty, s.top) {
			return true
		}
		for j, from := range s.slots {
			if (i != j || to.many) && pointsInto(to.ty, from.ty) {
				return true
			}
		}
	}
	return false
}

// pointsInto tells if a value of type to can have the address of memory that a
// value of type from has, not through another pointer.
func pointsInto(to, from types.Type) bool {
	wild := func(ty types.Type) bool {
		if isTypeParam(ty) {
			return true
		}
		switch u := ty.Underlying().(type) {
		case *types.Interface, *types.Signature:
			return true
		case *types.Basic:
			return u.Kind() == types.UnsafePointer || u.Kind() == types.Uintptr
		}
		return false
	}
	if wild(to) {
		return true
	}
	found := false
	// inline calls visit for the types of the parts of a value of type ty that
	// are not behind a pointer.
	var inline func(ty types.Type, visit func(types.Type))
	inline = func(ty types.Type, visit func(types.Type)) {
		visit(ty)
		if isTypeParam(ty) {
			return
		}
		switch u := ty.Underlying().(type) {
		case *types.Array:
			inline(u.Elem(), visit)
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				inline(u.Field(i).Type(), visit)
			}
		}
	}
	inline(from, func(from types.Type) {
		if wild(from) {
			found = true
			return
		}
		var cell types.Type // the memory of from is one or more values of this type
		isSlice := false
		switch u := from.Underlying().(type) {
		case *types.Pointer:
			cell = u.Elem()
		case *types.Slice:
			cell, isSlice = u.Elem(), true
		case *types.Map:
			found = found || types.Identical(to.Underlying(), u)
			return
		case *types.Chan:
			c, ok := to.Underlying().(*types.Chan) // a chan T is a <-chan T too
			found = found || ok && types.Identical(c.Elem(), u.Elem())
			return
		default:
			return
		}
		switch u := to.Underlying().(type) {
		case *types.Pointer:
			inline(cell, func(ty types.Type) { found = found || sameMemory(ty, u.Elem()) })
			if a, ok := u.Elem().Underlying().(*types.Array); ok && isSlice {
				found = found || sameMemory(cell, a.Elem()) // (*[1]T)(s)
			}
		case *types.Slice:
			found = found || isSlice && sameMemory(cell, u.Elem())
			inline(cell, func(ty types.Type) {
				if a, ok := ty.Underlying().(*types.Array); ok {
					found = found || sameMemory(a.Elem(), u.Elem())
				}
			})
		}
	})
	return found
}

// sameMemory tells if a pointer to a can be converted to a pointer to b.
func sameMemory(a, b types.Type) bool {
	return isTypeParam(a) || isTypeParam(b) || types.IdenticalIgnoreTags(a.Underlying(), b.Underlying())
}
