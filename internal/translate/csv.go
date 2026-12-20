package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// encoding/csv (issues #605, #609).
//
// The models (lean/Go2Lean/CsvRead.lean, CsvWrite.lean) are of two idioms,
// and the translator takes only these:
//
//   - A first Read of a reader that nothing else has: a csv.Reader of a
//     strings.Reader that strings.NewReader makes, held by variables that
//     have no other use, and a Read in the function that makes it, not in a
//     loop or a closure. The model gives the record of the first line, and
//     only whether the error is nil, io.EOF or another one: the text of
//     another error is a placeholder (Csv.parseError), so the program can
//     compare the error with nil and with io.EOF and nothing else (not
//     return it, not print it, not wrap it).
//   - A Write and a Flush on a buffer that only the writer and the function
//     use: the writer gives the bytes of the records to the buffer that
//     csv.NewWriter takes, and the program reads the buffer only after Flush
//     (the buffered bytes that Write has not flushed are not observable
//     before it). No Comma or UseCRLF, no Error, no WriteAll.
//
// A csv.Reader or csv.Writer is then a Lean value that the idiom needs: the
// string that the first Read parses, and (), as the buffer takes the bytes.
// Every other use is an error, with the reason.

// csvInfo is the result of checkCsv.
type csvInfo struct {
	reads      map[*ast.CallExpr]bool      // csv.NewReader(…) calls that are in the idiom
	newReaders map[*ast.CallExpr]csvSource // …and the string that they read
	newWriters map[*ast.CallExpr]bool      // csv.NewWriter(…) calls that are in the idiom
	writes     map[*ast.CallExpr]*stateOp  // w.Write(vals) calls: write the records to the buffer
	flushes    map[*ast.CallExpr]bool      // w.Flush() calls
	ok         map[ast.Node]bool           // the nodes of csv types that the idiom accepts
}

// csvSource is where the string of a reader comes from: the argument of
// strings.NewReader, or a variable that holds a new strings.Reader.
type csvSource struct {
	str ast.Expr // the argument of strings.NewReader, or nil
	rd  ast.Expr // the variable of the strings.Reader, or nil
}

func newCsvInfo() *csvInfo {
	return &csvInfo{
		reads: map[*ast.CallExpr]bool{}, newReaders: map[*ast.CallExpr]csvSource{}, newWriters: map[*ast.CallExpr]bool{},
		writes: map[*ast.CallExpr]*stateOp{}, flushes: map[*ast.CallExpr]bool{}, ok: map[ast.Node]bool{},
	}
}

func isCsvType(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "encoding/csv" && (name == "Reader" || name == "Writer")
}

// checkCsv validates the uses of encoding/csv in the package, and records the
// ones that are in an idiom of the models.
func (t *translator) checkCsv() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "encoding/csv" {
			uses = true
		}
	}
	if !uses {
		return
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if ok && fd.Doc != nil && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			failed := false
			if ok && fd.Body != nil {
				failed = t.csvFunc(fd)
			}
			if failed {
				continue // the reason is given: no second error for each node
			}
			// Every other value or type of a csv type is outside the idioms.
			ast.Inspect(d, func(n ast.Node) bool {
				e, isExpr := n.(ast.Expr)
				if !isExpr || t.csv.ok[n] {
					return true
				}
				if tv, has := t.info.Types[e]; has && tv.Type != nil && (isCsvType(tv.Type)) {
					t.unsupportedFix(e, "encoding/csv outside the first Read of a new strings.Reader, and Write and Flush on a buffer of the function",
						"a csv.Reader or csv.Writer other than in the first-Read idiom or the Write and Flush idiom (the models have only these)",
						"Use csv.NewReader(strings.NewReader(s)).Read() or a variable for each, read once with the error compared with nil and io.EOF only, or a csv.Writer on a local bytes.Buffer with Write and Flush, and read the buffer after Flush (issue #609)")
					return false
				}
				return true
			})
		}
	}
}

// csvFunc finds the idioms in the function.
func (t *translator) csvFunc(fd *ast.FuncDecl) (failed bool) {
	parent := map[ast.Node]ast.Node{}
	var stack []ast.Node
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if n == nil {
			stack = stack[:len(stack)-1]
			return true
		}
		if len(stack) > 0 {
			parent[n] = stack[len(stack)-1]
		} else {
			parent[n] = fd
		}
		stack = append(stack, n)
		return true
	})
	// inLoopOrLit tells if n is in a loop or a function literal that does not
	// contain anchor (so n can run more often than anchor).
	inLoopOrLit := func(n, anchor ast.Node) bool {
		for p := parent[n]; p != nil && p != fd; p = parent[p] {
			switch p.(type) {
			case *ast.FuncLit:
				return true
			case *ast.ForStmt, *ast.RangeStmt:
				if !(anchor.Pos() >= p.Pos() && anchor.End() <= p.End()) {
					return true
				}
			}
		}
		return false
	}
	// uses gives the identifiers that use the variable v (not its definition).
	uses := func(v types.Object) []*ast.Ident {
		var out []*ast.Ident
		ast.Inspect(fd.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && t.info.Uses[id] == v {
				out = append(out, id)
			}
			return true
		})
		return out
	}
	// defOf gives the right side of the single definition `v := e` or
	// `var v = e` of the variable, and the statement.
	defOf := func(v types.Object) (ast.Expr, ast.Node) {
		var rhs ast.Expr
		var at ast.Node
		n := 0
		ast.Inspect(fd.Body, func(m ast.Node) bool {
			switch m := m.(type) {
			case *ast.AssignStmt:
				for i, l := range m.Lhs {
					if id, ok := l.(*ast.Ident); ok && (t.info.Defs[id] == v || t.info.Uses[id] == v) {
						n++
						if m.Tok == token.DEFINE && len(m.Lhs) == len(m.Rhs) && t.info.Defs[id] == v {
							rhs, at = m.Rhs[i], m
						}
					}
				}
			case *ast.ValueSpec:
				for i, id := range m.Names {
					if t.info.Defs[id] == v {
						n++
						if len(m.Values) == len(m.Names) {
							rhs, at = m.Values[i], m
						} else if len(m.Values) == 0 {
							at = m
						}
					}
				}
			case *ast.RangeStmt:
				for _, k := range []ast.Expr{m.Key, m.Value} {
					if id, ok := k.(*ast.Ident); ok && (t.info.Defs[id] == v || t.info.Uses[id] == v) {
						n++
					}
				}
			}
			return true
		})
		if n != 1 {
			return nil, nil
		}
		return rhs, at
	}
	reject := func(n ast.Node, why string) {
		failed = true
		t.unsupportedFix(n, "encoding/csv "+why, why,
			"The model of encoding/csv is of two idioms only: the first Read of csv.NewReader on a new strings.Reader (the error compared with nil and io.EOF only), and Write and Flush of a csv.Writer on a local bytes.Buffer (issue #609)")
	}
	// errOK tells if every use of the error variable is a comparison with nil
	// or io.EOF, or the first argument of errors.Is(err, io.EOF).
	isEOF := func(e ast.Expr) bool {
		sel, ok := ast.Unparen(e).(*ast.SelectorExpr)
		if !ok {
			return false
		}
		v, ok := t.info.Uses[sel.Sel].(*types.Var)
		return ok && v.Pkg() != nil && v.Pkg().Path() == "io" && v.Name() == "EOF"
	}
	errOK := func(v types.Object) bool {
		for _, id := range uses(v) {
			switch p := parent[id].(type) {
			case *ast.BinaryExpr:
				other := p.Y
				if p.Y == ast.Expr(id) {
					other = p.X
				}
				if (p.Op == token.EQL || p.Op == token.NEQ) && (isNil(t.info, other) || isEOF(other)) {
					continue
				}
			case *ast.CallExpr:
				if isPkgFunc(t.info, p, "errors", "Is") && len(p.Args) == 2 && p.Args[0] == ast.Expr(id) && isEOF(p.Args[1]) {
					continue
				}
			}
			return false
		}
		return true
	}
	// callResult checks how the results of a call are taken: the two results
	// of Read go to a definition `x, err := call` (or `if x, err := call; …`),
	// and the error variable is only compared. needErr is false for a call whose
	// error is nil in the model (Write).
	var readResults func(c *ast.CallExpr) bool
	readResults = func(c *ast.CallExpr) bool {
		as, ok := parent[c].(*ast.AssignStmt)
		if !ok {
			_, isStmt := parent[c].(*ast.ExprStmt)
			return isStmt
		}
		if as.Tok != token.DEFINE || len(as.Lhs) != 2 || len(as.Rhs) != 1 {
			return false
		}
		id, ok := as.Lhs[1].(*ast.Ident)
		if !ok {
			return false
		}
		if id.Name == "_" {
			return true
		}
		v := t.info.Defs[id]
		return v != nil && errOK(v)
	}

	ast.Inspect(fd.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		switch {
		case isPkgFunc(t.info, c, "encoding/csv", "NewReader") && len(c.Args) == 1:
			// The source of the string.
			var src csvSource
			arg := ast.Unparen(c.Args[0])
			switch a := arg.(type) {
			case *ast.CallExpr:
				if !isPkgFunc(t.info, a, "strings", "NewReader") || len(a.Args) != 1 {
					reject(c, "csv.NewReader of a reader other than strings.NewReader(s) or a variable that holds one")
					return true
				}
				src.str = a.Args[0]
			case *ast.Ident:
				v := t.info.Uses[a]
				rhs, def := defOf(v)
				call, isCall := ast.Unparen(orNilExpr(rhs)).(*ast.CallExpr)
				if v == nil || def == nil || !isCall || !isPkgFunc(t.info, call, "strings", "NewReader") || len(uses(v)) != 1 {
					reject(c, "csv.NewReader of a strings.Reader that is not new or has another use (the model reads the whole input from its start)")
					return true
				}
				src.rd = a
			default:
				reject(c, "csv.NewReader of a reader other than strings.NewReader(s) or a variable that holds one")
				return true
			}
			// The reader: a call of Read on the result, or a variable with only that.
			var read *ast.CallExpr
			var anchor ast.Node = c
			switch p := parent[c].(type) {
			case *ast.SelectorExpr:
				if rc, ok := parent[p].(*ast.CallExpr); ok && rc.Fun == ast.Expr(p) && p.Sel.Name == "Read" && len(rc.Args) == 0 {
					read = rc
				}
			case *ast.AssignStmt:
				if p.Tok == token.DEFINE && len(p.Lhs) == 1 && len(p.Rhs) == 1 {
					if id, ok := p.Lhs[0].(*ast.Ident); ok {
						v := t.info.Defs[id]
						us := uses(v)
						if v != nil && len(us) == 1 {
							if sel, ok := parent[us[0]].(*ast.SelectorExpr); ok && sel.X == ast.Expr(us[0]) && sel.Sel.Name == "Read" {
								if rc, ok := parent[sel].(*ast.CallExpr); ok && rc.Fun == ast.Expr(sel) && len(rc.Args) == 0 {
									read = rc
									t.csv.ok[id] = true
									t.csv.ok[us[0]] = true
								}
							}
						}
					}
				}
			}
			if read == nil {
				reject(c, "a csv.Reader that is not read exactly once by Read() (a Comma or another field, ReadAll, a second Read and the other methods are not modelled)")
				return true
			}
			if inLoopOrLit(read, anchor) {
				reject(read, "a Read of a csv.Reader in a loop or a function literal that does not make the reader (the model gives the first record only)")
				return true
			}
			if !readResults(read) {
				reject(read, "the error of csv.Reader.Read used other than in a comparison with nil or io.EOF (the model has the text of a parse error as a placeholder)")
				return true
			}
			t.csv.reads[read] = true
			t.csv.newReaders[c] = src
			t.csv.ok[c] = true
			t.csv.ok[read.Fun.(*ast.SelectorExpr)] = true
			if rs, ok := ast.Unparen(read.Fun.(*ast.SelectorExpr).X).(*ast.CallExpr); ok {
				t.csv.ok[rs] = true
			}
		case isPkgFunc(t.info, c, "encoding/csv", "NewWriter") && len(c.Args) == 1:
			t.csvWriter(c, fd, parent, uses, defOf, reject)
		}
		return true
	})
	return failed
}

func orNilExpr(e ast.Expr) ast.Expr {
	if e == nil {
		return &ast.BadExpr{}
	}
	return e
}

// csvWriter validates `w := csv.NewWriter(b)` and the uses of w and b.
func (t *translator) csvWriter(c *ast.CallExpr, fd *ast.FuncDecl, parent map[ast.Node]ast.Node,
	uses func(types.Object) []*ast.Ident, defOf func(types.Object) (ast.Expr, ast.Node),
	reject func(ast.Node, string)) {
	as, ok := parent[c].(*ast.AssignStmt)
	if !ok || as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		reject(c, "csv.NewWriter other than as `w := csv.NewWriter(b)`")
		return
	}
	wid, ok := as.Lhs[0].(*ast.Ident)
	w := t.info.Defs[wid]
	if !ok || w == nil {
		reject(c, "csv.NewWriter other than as `w := csv.NewWriter(b)`")
		return
	}
	// The buffer: b of type *bytes.Buffer, or &b of a bytes.Buffer variable.
	arg := ast.Unparen(c.Args[0])
	ptr := true
	if u, isAddr := arg.(*ast.UnaryExpr); isAddr && u.Op == token.AND {
		arg, ptr = ast.Unparen(u.X), false
	}
	bid, ok := arg.(*ast.Ident)
	var b types.Object
	if ok {
		b = t.info.Uses[bid]
	}
	if b == nil {
		reject(c, "csv.NewWriter of a writer other than a local bytes.Buffer variable (or its address)")
		return
	}
	if typ, isPtr, ok := stateNamed(b.Type()); !ok || typ != "Buffer" || isPtr != ptr {
		reject(c, "csv.NewWriter of a writer other than a local bytes.Buffer variable (or its address)")
		return
	}
	// b is made in the function by a literal, new or var, and its other uses
	// are after Flush: the model of Write gives the bytes to the buffer at
	// the call, and the program reads it only after Flush.
	rhs, def := defOf(b)
	fresh := def != nil && b.Pos() > fd.Body.Lbrace && b.Pos() < fd.Body.Rbrace
	if fresh && rhs != nil {
		switch r := ast.Unparen(rhs).(type) {
		case *ast.UnaryExpr:
			lit, isLit := ast.Unparen(r.X).(*ast.CompositeLit)
			fresh = r.Op == token.AND && isLit && len(lit.Elts) == 0
		case *ast.CompositeLit:
			fresh = len(r.Elts) == 0
		case *ast.CallExpr:
			fresh = isBuiltinCall(t.info, r, "new")
		default:
			fresh = false
		}
	}
	if !fresh {
		reject(c, "csv.NewWriter of a buffer that is not made empty in the function (&bytes.Buffer{}, new(bytes.Buffer) or var b bytes.Buffer) or that is assigned again")
		return
	}
	var write []*ast.CallExpr
	var flush *ast.CallExpr
	for _, id := range uses(w) {
		sel, isSel := parent[id].(*ast.SelectorExpr)
		if !isSel || sel.X != ast.Expr(id) {
			reject(id, "a csv.Writer used other than for Write and Flush")
			return
		}
		call, isCall := parent[sel].(*ast.CallExpr)
		if !isCall || call.Fun != ast.Expr(sel) {
			reject(id, "a csv.Writer used other than for Write and Flush")
			return
		}
		switch {
		case sel.Sel.Name == "Write" && len(call.Args) == 1:
			write = append(write, call)
		case sel.Sel.Name == "Flush" && len(call.Args) == 0 && flush == nil:
			if _, isStmt := parent[call].(*ast.ExprStmt); !isStmt {
				reject(call, "a Flush that is not a statement")
				return
			}
			flush = call
		default:
			reject(sel.Sel, "csv.Writer."+sel.Sel.Name+" (the model has Write and one Flush; Comma, UseCRLF, Error, WriteAll and a second Flush are not modelled)")
			return
		}
		t.csv.ok[id] = true
	}
	if flush == nil || len(write) == 0 {
		reject(c, "a csv.Writer that is not flushed or never written")
		return
	}
	// Flush is a statement of the list that has the NewWriter statement, so
	// that code after Flush runs only after it.
	if parent[parent[flush]] != parent[as] {
		reject(flush, "a Flush that is not in the block of csv.NewWriter (the buffer would be read without it)")
		return
	}
	for _, wc := range write {
		if wc.Pos() < as.End() || wc.End() > flush.Pos() {
			reject(wc, "a Write that is not between csv.NewWriter and Flush")
			return
		}
		// Not in a function literal.
		for p := parent[wc]; p != nil && p != ast.Node(fd); p = parent[p] {
			if _, isLit := p.(*ast.FuncLit); isLit {
				reject(wc, "a Write in a function literal")
				return
			}
		}
		// The error of Write is nil in the model: any use is exact.
		if !csvWriteResultOK(parent[wc]) {
			reject(wc, "the result of csv.Writer.Write other than as a statement, or `err := w.Write(…)`")
			return
		}
	}
	// Uses of the buffer: NewWriter, then the others after Flush, and no
	// closure.
	for _, id := range uses(b) {
		if id == bid {
			continue
		}
		if id.Pos() < flush.End() {
			reject(id, "a use of the buffer of a csv.Writer before Flush (the buffered bytes are not known to the model)")
			return
		}
		for p := parent[id]; p != nil && p != ast.Node(fd); p = parent[p] {
			if _, isLit := p.(*ast.FuncLit); isLit {
				reject(id, "a use of the buffer of a csv.Writer in a function literal")
				return
			}
		}
		if u, isAddr := parent[id].(*ast.UnaryExpr); isAddr && u.Op == token.AND {
			reject(id, "the address of the buffer of a csv.Writer taken again")
			return
		}
	}
	for _, wc := range write {
		t.csv.writes[wc] = &stateOp{typ: "Buffer", method: "CsvWrite", recv: arg, ptr: ptr, write: true, args: wc.Args}
		t.csv.ok[wc.Fun] = true
		t.csv.ok[wc] = true
	}
	t.csv.flushes[flush] = true
	t.csv.ok[flush.Fun] = true
	t.csv.ok[wid] = true
	t.csv.ok[c] = true
	t.csv.newWriters[c] = true
}

// csvWriteResultOK tells if the parent of a call of Write takes its error as
// a statement or as `err := …`.
func csvWriteResultOK(p ast.Node) bool {
	switch p := p.(type) {
	case *ast.ExprStmt:
		return true
	case *ast.AssignStmt:
		return p.Tok == token.DEFINE && len(p.Lhs) == 1 && len(p.Rhs) == 1
	}
	return false
}

// isBuiltinCall tells if c calls the builtin function name.
func isBuiltinCall(info *types.Info, c *ast.CallExpr, name string) bool {
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	_, isB := info.Uses[id].(*types.Builtin)
	return isB && id.Name == name
}
