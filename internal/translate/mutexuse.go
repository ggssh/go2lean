package translate

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"slices"
	"strings"
)

// checkMutexUse rejects the uses of a mutex that are wrong in every run of
// a function, in one goroutine (issue #59).
//
// A sync.Mutex and a sync.RWMutex have no state in the model (sys.go): the
// calls do nothing. In Go, a second Lock of a mutex that the goroutine holds
// waits forever (a deadlock), and an Unlock of a mutex that is not locked is
// a fatal error that ends the program: no recover catches it. So a proof
// that a function returns would be wrong for such a function. The state of
// a mutex when the function starts is not known (a caller can hold it), but
// after a Lock or an Unlock in the function it is. checkMutexUse follows the
// statements of the body and records an error for:
//
//   - a Lock or an RLock of a mutex that the function locked (Lock), and a
//     Lock of a mutex that it read-locked (RLock): a deadlock;
//   - an Unlock or an RUnlock of a mutex that the function unlocked
//     (Unlock), an Unlock of a mutex that it read-locked, and an RUnlock of
//     a mutex that it locked: a fatal error;
//   - a return where one of the lists of deferred calls that the function can
//     have there is wrong in the state of the mutex, and a second deferred
//     Unlock: a fatal error.
//
// A mutex that is a variable of the function, and that only calls of its
// methods use, is not locked at the start (ownMutexes). The body of a function
// literal is followed as a function of its own.
//
// The state is followed through blocks, both branches of an if and the cases
// of a switch and a select, each with its init statement. It is not known after a loop that uses the mutex,
// and after two branches or cases that give it two states: a misuse there that
// happens on one path only is not found, and neither is one through another
// function (a helper that locks, or a caller that holds the lock), one of a
// copy of a locked mutex, nor the second RUnlock of a mutex that a caller can
// hold. docs/trust.md has these
// limits (issue #972), and the differential test (internal/diff,
// TestLockMisuse) shows the one of the helper.
func (f *funcCtx) checkMutexUse(body *ast.BlockStmt) {
	if body == nil {
		return
	}
	w := &mutexWalk{f: f, own: f.ownMutexes(body)}
	if st := w.stmts(body.List, mutexState{locks: map[string]lockState{}, deferred: map[string][]string{}}); st.live() {
		w.atReturn(st, body.Rbrace)
	}
	ast.Inspect(body, func(n ast.Node) bool {
		if lit, ok := n.(*ast.FuncLit); ok {
			f.checkMutexUse(lit.Body)
			return false // it looks at the literals in the literal
		}
		return true
	})
}

// lockState is what the function knows of a mutex.
type lockState int

const (
	lockUnknown lockState = iota
	lockHeld              // the function locked it (Lock)
	lockRHeld             // the function read-locked it (RLock); a caller can have done it too
	lockFree              // no one holds it: the function unlocked it (Unlock), or made it
	lockRHeld1            // one read lock, and lockRHeld1 + n for n more
)

// readLocked tells if the function holds a read lock.
func (s lockState) readLocked() bool { return s == lockRHeld || s >= lockRHeld1 }

// after gives the state after a call of a method in the state s, and the
// reason if the call is a fatal error or waits forever.
func (s lockState) after(method string) (next lockState, why string) {
	switch method {
	case "Lock":
		if s == lockHeld {
			why = "it is locked"
		} else if s.readLocked() {
			why = "it is read-locked"
		}
		return lockHeld, why
	case "RLock":
		switch {
		case s == lockHeld:
			return lockRHeld, "it is locked"
		case s == lockFree:
			return lockRHeld1, ""
		case s >= lockRHeld1:
			return s + 1, ""
		}
		return lockRHeld, ""
	case "Unlock":
		if s == lockFree {
			why = "this function unlocked it, or never locked it"
		} else if s.readLocked() {
			why = "this function read-locked it, and did not lock it"
		}
		return lockFree, why
	case "RUnlock":
		switch {
		case s == lockFree:
			return lockFree, "this function unlocked it, or never locked it"
		case s == lockHeld:
			return lockUnknown, "this function locked it, and did not read-lock it"
		case s == lockRHeld1:
			return lockFree, ""
		case s > lockRHeld1:
			return s - 1, ""
		}
	}
	// The caller can hold more read locks: the count is not known.
	return lockUnknown, ""
}

// mutexState is the state of the mutexes at a point of the body. locks is
// nil after a return (no path goes on).
type mutexState struct {
	locks map[string]lockState
	// deferred has the lists of deferred calls that the paths to this point
	// give a mutex, each as the methods with spaces between them, in the order
	// of the defer statements. A mutex with no entry has the one empty list.
	deferred map[string][]string
}

func (s mutexState) live() bool { return s.locks != nil }

func (s mutexState) clone() mutexState {
	return mutexState{locks: maps.Clone(s.locks), deferred: maps.Clone(s.deferred)}
}

// lists gives the lists of deferred calls of a mutex.
func (s mutexState) lists(key string) []string {
	if l, ok := s.deferred[key]; ok {
		return l
	}
	return []string{""}
}

// merge gives the state after two paths: the locks that both know, and the
// lists of deferred calls of both.
func merge(a, b mutexState) mutexState {
	if !a.live() {
		return b
	}
	if !b.live() {
		return a
	}
	out := mutexState{locks: map[string]lockState{}, deferred: map[string][]string{}}
	for k, v := range a.locks {
		if b.locks[k] == v {
			out.locks[k] = v
		}
	}
	for _, m := range []map[string][]string{a.deferred, b.deferred} {
		for k := range m {
			l := slices.Concat(a.lists(k), b.lists(k))
			slices.Sort(l)
			out.deferred[k] = slices.Compact(l)
		}
	}
	return out
}

type mutexWalk struct {
	f *funcCtx
	// own has the mutexes that each declaration makes, by its identifier: the
	// variables that only calls of the methods of a mutex use.
	own map[*ast.Ident][]string
}

// ownMutexes finds the variables of the body that are a mutex, an array of
// mutexes or a pointer to a new mutex, that start with the zero value, and that the body uses only for
// calls of the methods of a mutex, not in a function literal. So nothing else
// can lock them.
func (f *funcCtx) ownMutexes(body *ast.BlockStmt) map[*ast.Ident][]string {
	info := f.t.info
	w := &mutexWalk{f: f}
	decls := map[types.Object]*ast.Ident{}
	uses, calls := map[types.Object]int{}, map[types.Object]int{}
	declare := func(id *ast.Ident) {
		if v, ok := info.Defs[id].(*types.Var); ok {
			decls[v] = id
		}
	}
	// zero tells if e is T{}, &T{} or new(T).
	zero := func(e ast.Expr) bool {
		e = ast.Unparen(e)
		if u, ok := e.(*ast.UnaryExpr); ok && u.Op == token.AND {
			e = ast.Unparen(u.X)
		}
		if c, ok := e.(*ast.CallExpr); ok {
			return isBuiltinCall(info, c, "new")
		}
		c, ok := e.(*ast.CompositeLit)
		return ok && len(c.Elts) == 0
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.ValueSpec:
			for i, id := range n.Names {
				if len(n.Values) == 0 && !isPointerType(info.Defs[id].Type()) || len(n.Values) == len(n.Names) && zero(n.Values[i]) {
					declare(id)
				}
			}
		case *ast.AssignStmt:
			if n.Tok == token.DEFINE && len(n.Lhs) == len(n.Rhs) {
				for i, l := range n.Lhs {
					if zero(n.Rhs[i]) {
						declare(l.(*ast.Ident))
					}
				}
			}
		case *ast.Ident:
			if v, ok := info.Uses[n].(*types.Var); ok {
				uses[v]++
			}
		}
		return true
	})
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.CallExpr:
			if _, _, ok := w.mutexOp(n); ok {
				x := ast.Unparen(n.Fun).(*ast.SelectorExpr).X
				if v := directRoot(info, x); v != nil {
					calls[v]++
				}
			}
		}
		return true
	})
	own := map[*ast.Ident][]string{}
	for v, id := range decls {
		if uses[v] != calls[v] {
			continue
		}
		key := varKey(v)
		ty := v.Type()
		if p, ok := ty.(*types.Pointer); ok {
			ty = p.Elem()
		}
		if isMutexType(ty) {
			own[id] = []string{key}
		} else if a, ok := v.Type().Underlying().(*types.Array); ok && isMutexType(a.Elem()) {
			for i := int64(0); i < min(a.Len(), 64); i++ {
				own[id] = append(own[id], fmt.Sprintf("%s[%d]", key, i))
			}
		}
	}
	return own
}

func isMutexType(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "sync" && (name == "Mutex" || name == "RWMutex") && !ptr
}

// varKey names a variable: two variables can have one name.
func varKey(v types.Object) string { return fmt.Sprintf("%s@%d", v.Name(), v.Pos()) }

// mutexName gives the Go text of a key.
func mutexName(key string) string { return varKeyPos.ReplaceAllString(key, "") }

var varKeyPos = regexp.MustCompile(`@\d+`)

// mutexOp gives the mutex (as a key: see mutexKey) and the method
// of a call of Lock, Unlock, RLock or RUnlock, or ok false.
func (w *mutexWalk) mutexOp(e ast.Expr) (key, method string, ok bool) {
	c, isCall := ast.Unparen(e).(*ast.CallExpr)
	if !isCall {
		return "", "", false
	}
	sel, isSel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !isSel {
		return "", "", false
	}
	fn := w.f.t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "sync" {
		return "", "", false
	}
	sig, _ := fn.Type().(*types.Signature)
	if sig == nil || sig.Recv() == nil {
		return "", "", false
	}
	_, rname, _ := sysNamed(sig.Recv().Type())
	if rname != "Mutex" && rname != "RWMutex" {
		return "", "", false
	}
	switch fn.Name() {
	case "Lock", "Unlock", "RLock", "RUnlock":
	default:
		return "", "", false
	}
	key, ok = w.mutexKey(sel.X)
	return key, fn.Name(), ok
}

// mutexKey gives a name for the mutex e if it names one mutex in each
// evaluation: a variable, or fields, pointers and elements of an array with a
// constant index from a variable (mu, c.mu, (*p).mu, a[0]). Another index
// (a[i].mu) or a call can name another mutex each time.
func (w *mutexWalk) mutexKey(e ast.Expr) (string, bool) {
	info := w.f.t.info
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if o := info.Uses[x]; o != nil {
			return varKey(o), true
		}
	case *ast.SelectorExpr:
		key, ok := w.mutexKey(x.X)
		return key + "." + x.Sel.Name, ok
	case *ast.StarExpr:
		key, ok := w.mutexKey(x.X)
		return "(*" + key + ")", ok
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return w.mutexKey(x.X)
		}
	case *ast.IndexExpr:
		_, isArray := info.TypeOf(x.X).Underlying().(*types.Array)
		if v := info.Types[x.Index].Value; v != nil && isArray {
			key, ok := w.mutexKey(x.X)
			return key + "[" + constant.ToInt(v).ExactString() + "]", ok
		}
	}
	return "", false
}

// stmts follows a list of statements and gives the state after them.
func (w *mutexWalk) stmts(list []ast.Stmt, st mutexState) mutexState {
	for _, s := range list {
		if !st.live() {
			return st
		}
		st = w.stmt(s, st)
	}
	return st
}

func (w *mutexWalk) stmt(s ast.Stmt, st mutexState) mutexState {
	switch s := s.(type) {
	case *ast.ExprStmt:
		if key, m, ok := w.mutexOp(s.X); ok {
			w.op(s.X, key, m, st)
		}
	case *ast.DeferStmt:
		if key, m, ok := w.mutexOp(s.Call); ok {
			w.deferOp(s, key, m, st)
		}
	case *ast.DeclStmt:
		if g, ok := s.Decl.(*ast.GenDecl); ok {
			for _, spec := range g.Specs {
				if v, ok := spec.(*ast.ValueSpec); ok {
					for _, id := range v.Names {
						w.declare(id, st)
					}
				}
			}
		}
	case *ast.AssignStmt:
		for _, l := range s.Lhs {
			if id, ok := l.(*ast.Ident); ok {
				w.declare(id, st)
			}
		}
	case *ast.ReturnStmt:
		w.atReturn(st, s.Pos())
		return mutexState{}
	case *ast.BlockStmt:
		return w.stmts(s.List, st)
	case *ast.LabeledStmt:
		return w.stmt(s.Stmt, st)
	case *ast.IfStmt:
		st = w.init(s.Init, st)
		then := w.stmts(s.Body.List, st.clone())
		els := st.clone()
		if s.Else != nil {
			els = w.stmt(s.Else, els)
		}
		return merge(then, els)
	case *ast.ForStmt:
		st = w.init(s.Init, st)
		used := w.used(s.Body)
		if s.Post != nil {
			maps.Copy(used, w.used(s.Post))
		}
		return w.loop(used, s.Body, st)
	case *ast.RangeStmt:
		return w.loop(w.used(s.Body), s.Body, st)
	case *ast.SwitchStmt:
		return w.cases(s, s.Body, w.init(s.Init, st))
	case *ast.TypeSwitchStmt:
		return w.cases(s, s.Body, w.init(s.Init, st))
	case *ast.SelectStmt:
		return w.cases(s, s.Body, st)
	}
	return st
}

// init follows the init statement of an if, a for or a switch.
func (w *mutexWalk) init(s ast.Stmt, st mutexState) mutexState {
	if s == nil {
		return st
	}
	return w.stmt(s, st)
}

// declare records the mutexes of a variable that the function makes.
func (w *mutexWalk) declare(id *ast.Ident, st mutexState) {
	for _, key := range w.own[id] {
		st.locks[key] = lockFree
	}
}

// loop follows the body of a loop. It runs any number of times: the mutexes
// that the loop uses are not known in it or after it. A second Lock in one run of
// the body is still found.
func (w *mutexWalk) loop(used map[string]bool, body *ast.BlockStmt, st mutexState) mutexState {
	for k := range used {
		delete(st.locks, k)
	}
	after := w.stmts(body.List, st.clone())
	for k := range used {
		delete(after.locks, k)
	}
	return merge(st, after)
}

// cases follows the cases of a switch or a select: one of them runs, or none
// if there is no default (a select waits for one).
func (w *mutexWalk) cases(s ast.Stmt, body *ast.BlockStmt, st mutexState) mutexState {
	_, isSelect := s.(*ast.SelectStmt)
	hasDefault := isSelect || len(body.List) == 0
	jumps := false // a break leaves a case early
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.BranchStmt:
			jumps = jumps || n.Tok != token.FALLTHROUGH
		}
		return true
	})
	var out, prev mutexState
	if len(body.List) == 0 {
		return st
	}
	for _, c := range body.List {
		var list []ast.Stmt
		switch c := c.(type) {
		case *ast.CaseClause:
			list = c.Body
			hasDefault = hasDefault || c.List == nil
		case *ast.CommClause:
			list = c.Body
		}
		res := w.stmts(list, merge(st.clone(), prev))
		prev = mutexState{}
		if len(list) > 0 {
			if b, ok := list[len(list)-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH {
				prev = res
				continue
			}
		}
		out = merge(out, res)
	}
	if !hasDefault || jumps {
		out = merge(out, st)
	}
	if jumps {
		for k := range w.used(body) {
			delete(out.locks, k)
		}
	}
	return out
}

// used gives the mutexes that a statement locks or unlocks.
func (w *mutexWalk) used(s ast.Stmt) map[string]bool {
	used := map[string]bool{}
	ast.Inspect(s, func(n ast.Node) bool {
		if e, ok := n.(ast.Expr); ok {
			if key, _, ok := w.mutexOp(e); ok {
				used[key] = true
			}
		}
		return true
	})
	return used
}

// op records an error for a call of a method of a mutex that is wrong in its
// state, and changes the state.
func (w *mutexWalk) op(at ast.Expr, key, method string, st mutexState) {
	t := w.f.t
	s := st.locks[key]
	st.locks[key], _ = s.after(method)
	key = mutexName(key)
	switch method {
	case "Lock":
		switch {
		case s == lockHeld:
			t.errorf(at.Pos(), "a second Lock of %s, which this function locked (in Go the goroutine waits for itself forever: a deadlock; the model of a mutex has no state)", key)
		case s.readLocked():
			t.errorf(at.Pos(), "a Lock of %s, which this function read-locked (in Go the goroutine waits for itself forever: a deadlock; the model of a mutex has no state)", key)
		}
	case "RLock":
		if s == lockHeld {
			t.errorf(at.Pos(), "an RLock of %s, which this function locked (in Go the goroutine waits for itself forever: a deadlock; the model of a mutex has no state)", key)
		}
	case "Unlock":
		switch {
		case s == lockFree:
			t.errorf(at.Pos(), "an Unlock of %s, which this function unlocked or never locked (in Go a fatal error ends the program: unlock of unlocked mutex; the model of a mutex has no state)", key)
		case s.readLocked():
			t.errorf(at.Pos(), "an Unlock of %s, which this function read-locked (in Go a fatal error ends the program: Unlock of unlocked RWMutex; use RUnlock)", key)
		}
	case "RUnlock":
		switch s {
		case lockFree:
			t.errorf(at.Pos(), "an RUnlock of %s, which this function unlocked or never locked (in Go a fatal error ends the program: RUnlock of unlocked RWMutex; the model of a mutex has no state)", key)
		case lockHeld:
			t.errorf(at.Pos(), "an RUnlock of %s, which this function locked (in Go a fatal error ends the program: RUnlock of unlocked RWMutex; use Unlock)", key)
		}
	}
}

// deferOp adds a deferred call to the lists of the mutex.
func (w *mutexWalk) deferOp(at *ast.DeferStmt, key, method string, st mutexState) {
	lists := st.lists(key)
	if method == "Unlock" && slices.ContainsFunc(lists, func(l string) bool {
		return strings.HasSuffix(l, " Unlock")
	}) {
		w.f.t.errorf(at.Pos(), "a second deferred Unlock of %s (in Go the two run at the return, and the second is a fatal error that ends the program: unlock of unlocked mutex; the model of a mutex has no state)", mutexName(key))
		return
	}
	out := make([]string, len(lists))
	for i, l := range lists {
		out[i] = l + " " + method
	}
	st.deferred[key] = out
}

// atReturn runs each list of deferred calls at a return, the last call first,
// and records an error for a call that is wrong in the state of the mutex.
func (w *mutexWalk) atReturn(st mutexState, at token.Pos) {
	for _, key := range slices.Sorted(maps.Keys(st.deferred)) {
		for _, l := range st.deferred[key] {
			s, why, bad := st.locks[key], "", ""
			for _, m := range slices.Backward(strings.Fields(l)) {
				if s, why = s.after(m); why != "" {
					bad = m
					break
				}
			}
			if bad == "" {
				continue
			}
			end := "a fatal error ends the program"
			if strings.HasSuffix(bad, "RLock") || bad == "Lock" {
				end = "the goroutine waits forever"
			}
			w.f.t.errorf(at, "a return where the deferred %s of %s runs, but %s (in Go %s; the model of a mutex has no state)", bad, mutexName(key), why, end)
			break
		}
	}
}
