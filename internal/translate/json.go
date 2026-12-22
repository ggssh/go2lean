package translate

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
	"unicode"
)

// encoding/json (issues #475, #358).
//
// The models support plain strings and maps of plain strings. A fresh slice
// of plain strings can be decoded when its uses cannot observe nil or capacity.
// Marshal also supports one statically selected MarshalText callback.
// Unmarshal and wrapped MarshalText errors are observable only as nil or non-nil.

type jsonInfo struct {
	marshal     map[*ast.CallExpr]string
	marshalText map[*ast.CallExpr]*types.Func
	unmarshal   map[*ast.CallExpr]*stateOp
}

func newJsonInfo() *jsonInfo {
	return &jsonInfo{
		marshal:     map[*ast.CallExpr]string{},
		marshalText: map[*ast.CallExpr]*types.Func{},
		unmarshal:   map[*ast.CallExpr]*stateOp{},
	}
}

// isPlainString tells if ty is the type string (not a named type, and not a
// type with a method).
func isPlainString(ty types.Type) bool {
	b, ok := ty.(*types.Basic)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
}

// jsonShape classifies the concrete value passed through the any parameter.
// Unalias permits aliases of the supported types but not defined types, which
// can have codec methods on the value or its pointer.
func jsonShape(ty types.Type) string {
	switch u := types.Unalias(ty).(type) {
	case *types.Basic:
		if isPlainString(u) {
			return "String"
		}
	case *types.Map:
		if isPlainString(types.Unalias(u.Key())) && isPlainString(types.Unalias(u.Elem())) {
			return "StringMap"
		}
	case *types.Slice:
		if isPlainString(types.Unalias(u.Elem())) {
			return "StringSlice"
		}
	}
	return ""
}

// jsonMarshalTextMethod is also the implicit dependency used by newScope.
// See docs/subset.md for the agreement between method lookup and ordering.
func (t *translator) jsonMarshalTextMethod(c *ast.CallExpr) (*types.Func, string) {
	if !isPkgFunc(t.info, c, "encoding/json", "Marshal") || len(c.Args) != 1 {
		return nil, ""
	}
	ty := t.info.TypeOf(c.Args[0])
	if ty == nil || jsonShape(ty) != "" {
		return nil, ""
	}
	// Marshal receives the value boxed in any. Its top-level reflected
	// value is not addressable, even if the argument expression was.
	methods := types.NewMethodSet(ty)
	text := jsonCodecMethod(methods, "MarshalText")
	if text == nil {
		return nil, ""
	}
	if jsonCodecMethod(methods, "MarshalJSON") != nil {
		return nil, "MarshalJSON takes precedence over MarshalText"
	}
	named, ok := types.Unalias(ty).(*types.Named)
	if !ok || named.Obj().Pkg() != t.pkg || types.IsInterface(named) || named.TypeParams().Len() != 0 {
		return nil, "MarshalText requires a concrete nongeneric value type of this package"
	}
	fn := text.Obj().(*types.Func)
	if len(text.Index()) != 1 || !types.Identical(fn.Type().(*types.Signature).Recv().Type(), named) {
		return nil, "MarshalText requires a directly declared value-receiver method"
	}
	if !jsonTextValue(named) {
		return nil, "MarshalText requires a receiver made of scalar, array or struct values without shared storage"
	}
	return fn, ""
}

func jsonCodecMethod(methods *types.MethodSet, name string) *types.Selection {
	s := methods.Lookup(nil, name)
	if s == nil {
		return nil
	}
	sig := s.Type().(*types.Signature)
	if sig.Params().Len() != 0 || sig.Results().Len() != 2 ||
		!types.Identical(sig.Results().At(0).Type(), types.NewSlice(types.Typ[types.Uint8])) ||
		!types.Identical(sig.Results().At(1).Type(), types.Universe.Lookup("error").Type()) {
		return nil
	}
	return s
}

// jsonTextValue excludes any value from which the callback can reach the
// caller's mutable storage, including fields containing heap references.
func jsonTextValue(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Array:
		return jsonTextValue(u.Elem())
	case *types.Struct:
		for field := range u.Fields() {
			if !jsonTextValue(field.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

func (t *translator) jsonMarshalTextHasBody(fd *ast.FuncDecl) bool {
	if fd == nil || fd.Body == nil || t.defDirective(fd) != nil {
		return false
	}
	if fd.Doc != nil {
		for _, comment := range fd.Doc.List {
			kind, _, _ := strings.Cut(comment.Text, " ")
			if kind == "//lean:trusted" {
				return false
			}
		}
	}
	return true
}

// jsonMarshalTextErrorOnlyNil checks the wrapper's error result before it
// enters the model, where it has only the meaning of a non-nil error.
func (t *translator) jsonMarshalTextErrorOnlyNil(c *ast.CallExpr, comments []*ast.CommentGroup, parent map[ast.Node]ast.Node, uses func(types.Object) []*ast.Ident) bool {
	var expr ast.Node = c
	for p, ok := parent[expr].(*ast.ParenExpr); ok; p, ok = parent[expr].(*ast.ParenExpr) {
		expr = p
	}
	var id *ast.Ident
	switch p := parent[expr].(type) {
	case *ast.ExprStmt:
		return true
	case *ast.AssignStmt:
		if len(p.Lhs) == 2 && len(p.Rhs) == 1 {
			id, _ = ast.Unparen(p.Lhs[1]).(*ast.Ident)
		}
	case *ast.ValueSpec:
		if len(p.Names) == 2 && len(p.Values) == 1 {
			id = p.Names[1]
		}
	}
	if id == nil {
		return false
	}
	if id.Name == "_" {
		return true
	}
	v := t.info.Defs[id]
	if v == nil || !types.Identical(v.Type(), types.Universe.Lookup("error").Type()) {
		return false
	}
	for _, use := range uses(v) {
		var operand ast.Expr = use
		for p, ok := parent[operand].(*ast.ParenExpr); ok; p, ok = parent[operand].(*ast.ParenExpr) {
			operand = p
		}
		b, ok := parent[operand].(*ast.BinaryExpr)
		if !ok || (b.Op != token.EQL && b.Op != token.NEQ) {
			return false
		}
		other := b.Y
		if b.Y == operand {
			other = b.X
		}
		if !isNil(t.info, other) {
			return false
		}
	}
	// Loop contracts are parsed separately from the Go body and can use
	// errors.Is or compare with sentinels. Keep the opaque wrapper out of them.
	for _, group := range comments {
		if group.End() < v.Pos() || !v.Parent().Contains(group.Pos()) {
			continue
		}
		for _, comment := range group.List {
			if !strings.HasPrefix(comment.Text, "//lean:") {
				continue
			}
			for _, name := range strings.FieldsFunc(comment.Text, func(r rune) bool {
				return !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_'
			}) {
				if name == v.Name() {
					return false
				}
			}
		}
	}
	return true
}

func (t *translator) rejectJSONMarshalText(c *ast.CallExpr, reason string) string {
	return t.unsupportedFix(c, "encoding/json.Marshal with MarshalText",
		"json.Marshal: "+reason,
		"Use a translated, read-only local MarshalText value-receiver method and only compare the returned error with nil.")
}

// jsonMarshalTextTerm is called after dependency ordering and effect analyses.
// In particular, an unsupported method may have been left out of an imported
// or partly verified package, even though Go's method set still contains it.
func (f *funcCtx) jsonMarshalTextTerm(c *ast.CallExpr, fn *types.Func) string {
	t := f.t
	if why := t.jsonTextCallbackReason(fn, map[*types.Func]bool{}); why != "" {
		return t.rejectJSONMarshalText(c, "MarshalText cannot be used here: "+why)
	}
	if len(t.inout[fn]) != 0 {
		return t.rejectJSONMarshalText(c, "MarshalText writes its receiver")
	}
	name := "_root_." + t.names().Namespace + "." + t.funcLeanName(fn)
	return "Std.jsonMarshalText " + name + " " + atom(f.value(c.Args[0]))
}

// The selected receiver contains no shared storage. This walk checks the other
// ways the callback and its direct helpers could reach outside that value.
// Ordinary translation still checks the operations on local storage.
func (t *translator) jsonTextCallbackReason(fn *types.Func, seen map[*types.Func]bool) string {
	fn = fn.Origin()
	if seen[fn] {
		return "" // a recursive helper: its own translation checks the cycle
	}
	seen[fn] = true
	fd := t.declOf(fn)
	switch {
	case !t.jsonMarshalTextHasBody(fd):
		return fn.Name() + " has no translated body"
	case t.scope.dropped[fn]:
		return fn.Name() + " was left out (" + t.scope.why[fn] + ")"
	case t.inputs[fn] || t.heapFuncs[fn]:
		return fn.Name() + " does not run in GoM (it uses an input or shared state)"
	case len(t.badReslices(fd.Body)) != 0:
		// Go can return where the model panics, and the callback has no error.
		return fn.Name() + " reslices beyond a statically known length (Go can use spare capacity)"
	}
	start, end := t.fset.Position(fd.Pos()), t.fset.Position(fd.End())
	for _, err := range t.errs {
		if err.Pos.Filename == start.Filename && start.Offset <= err.Pos.Offset && err.Pos.Offset < end.Offset {
			reason, _, _ := strings.Cut(err.Msg, "\n")
			return fn.Name() + " did not translate (" + reason + ")"
		}
	}
	var why string
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		if why != "" {
			return false
		}
		switch n := n.(type) {
		case *ast.FuncLit, *ast.GoStmt, *ast.DeferStmt, *ast.SendStmt, *ast.SelectStmt:
			why = "the callback uses a function literal, goroutine, defer or channel"
		case *ast.UnaryExpr:
			if n.Op == token.ARROW {
				why = "the callback receives from a channel"
			}
		case *ast.RangeStmt:
			if ty := t.info.TypeOf(n.X); ty != nil {
				switch ty.Underlying().(type) {
				case *types.Chan, *types.Map, *types.Signature:
					why = "the callback ranges over a channel, map or function"
				}
			}
		case *ast.Ident:
			if v, ok := t.info.Uses[n].(*types.Var); ok && v.Pkg() != nil && v.Parent() == v.Pkg().Scope() {
				why = "the callback uses the package variable " + v.Name()
			}
		case *ast.CallExpr:
			why = t.jsonTextCallReason(n, seen)
		}
		return why == ""
	})
	return why
}

func (t *translator) jsonTextCallReason(c *ast.CallExpr, seen map[*types.Func]bool) string {
	if t.info.Types[c.Fun].IsType() {
		return ""
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok {
			switch b.Name() {
			case "len", "min", "max", "make", "new", "append", "copy", "delete", "clear", "panic", "complex", "real", "imag":
				return ""
			}
			return "the callback calls the builtin " + b.Name()
		}
	}
	callee := t.callee(c)
	if callee == nil || callee.Pkg() == nil {
		return "the callback calls a function value"
	}
	sig := callee.Type().(*types.Signature)
	if recv := sig.Recv(); recv != nil && types.IsInterface(recv.Type()) {
		return "the callback calls an interface method"
	}
	if callee.Pkg() == t.pkg {
		origin := callee.Origin().Type().(*types.Signature)
		if origin.TypeParams().Len() != 0 || origin.RecvTypeParams().Len() != 0 {
			return "the callback calls a generic function or method"
		}
		return t.jsonTextCallbackReason(callee, seen)
	}
	if sig.Recv() == nil {
		path := callee.Pkg().Path()
		switch path + "." + callee.Name() {
		case "errors.New", "encoding/hex.Encode", "encoding/hex.EncodeToString", "encoding/hex.EncodedLen", "encoding/json.Marshal", "encoding/json.Unmarshal":
			return ""
		}
		if path == "strconv" {
			return ""
		}
	}
	return "the callback calls " + callee.FullName() + " (its effects are not checked)"
}

// freshJSONCollection requires a local owned destination with no use before
// decode, and excludes repeated execution of the decode with the same target.
// For slices, only operations on the items are admitted after decode.
func (t *translator) freshJSONCollection(
	c *ast.CallExpr, target *ast.Ident, uses []*ast.Ident, shape string, parent map[ast.Node]ast.Node,
) bool {
	for n := parent[c]; n != nil; n = parent[n] {
		switch n.(type) {
		case *ast.ForStmt, *ast.RangeStmt, *ast.FuncLit:
			return false
		}
	}
	obj := t.info.Uses[target]
	var init ast.Expr
	found := false
	for n, p := range parent {
		id, ok := n.(*ast.Ident)
		if !ok || t.info.Defs[id] != obj {
			continue
		}
		switch decl := p.(type) {
		case *ast.ValueSpec:
			if len(decl.Names) == 1 && len(decl.Values) <= 1 {
				found = true
				if len(decl.Values) == 1 {
					init = decl.Values[0]
				}
			}
		case *ast.AssignStmt:
			if decl.Tok == token.DEFINE && len(decl.Lhs) == 1 && len(decl.Rhs) == 1 {
				found, init = true, decl.Rhs[0]
			}
		}
		break
	}
	if !found {
		return false
	}
	if init != nil {
		lit, ok := ast.Unparen(init).(*ast.CompositeLit)
		if !ok || (shape == "StringSlice" && len(lit.Elts) != 0) {
			return false
		}
	}
	for _, use := range uses {
		if use == target {
			continue
		}
		if use.Pos() < c.End() {
			return false
		}
		var expr ast.Node = use
		for p, ok := parent[expr].(*ast.ParenExpr); ok; p, ok = parent[expr].(*ast.ParenExpr) {
			expr = p
		}
		if shape == "StringMap" {
			if p, ok := parent[expr].(*ast.UnaryExpr); ok && p.Op == token.AND {
				return false
			}
			continue
		}
		switch p := parent[expr].(type) {
		case *ast.RangeStmt:
			if p.X == expr {
				continue
			}
		case *ast.IndexExpr:
			if p.X == expr {
				continue
			}
		case *ast.CallExpr:
			if isBuiltinCall(t.info, p, "len") && len(p.Args) == 1 && p.Args[0] == expr {
				continue
			}
		}
		return false
	}
	return true
}

func (t *translator) checkJson() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "encoding/json" {
			uses = true
		}
	}
	if !uses {
		return
	}
	reject := func(n ast.Node, why string) {
		t.unsupportedFix(n, "encoding/json "+why, why,
			"Use json.Marshal of a plain string or map[string]string, or json.Unmarshal into a local string or a fresh local map[string]string or []string. Unmarshal errors can only be compared with nil (issue #475).")
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil || (fd.Doc != nil && docHas(fd.Doc, "//lean:trusted")) {
				continue
			}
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
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				c, ok := n.(*ast.CallExpr)
				if !ok {
					return true
				}
				switch {
				case isPkgFunc(t.info, c, "encoding/json", "Marshal") && len(c.Args) == 1:
					shape := jsonShape(t.typeOf(c.Args[0]))
					if shape == "String" || shape == "StringMap" {
						t.json.marshal[c] = shape
						return true
					}
					method, why := t.jsonMarshalTextMethod(c)
					if (method != nil || why != "") && !t.jsonMarshalTextHasBody(fd) {
						return true // the body of a trusted or contract-only caller is not emitted
					}
					switch {
					case why != "":
						t.rejectJSONMarshalText(c, why)
					case method == nil:
						reject(c, "json.Marshal requires a plain string or map[string]string (other types can have a different encoding or invoke codec methods)")
					case fd.Name.Name == "init" && fd.Recv == nil:
						t.rejectJSONMarshalText(c, "MarshalText dispatch in an init function")
					case !t.jsonMarshalTextErrorOnlyNil(c, file.Comments, parent, uses):
						t.rejectJSONMarshalText(c, "the error from MarshalText can only be discarded or compared with nil in Go code (it cannot appear in a contract)")
					default:
						t.json.marshalText[c] = method
					}
				case isPkgFunc(t.info, c, "encoding/json", "Unmarshal") && len(c.Args) == 2:
					u, isAddr := ast.Unparen(c.Args[1]).(*ast.UnaryExpr)
					var id *ast.Ident
					if isAddr && u.Op == token.AND {
						id, _ = ast.Unparen(u.X).(*ast.Ident)
					}
					var v types.Object
					if id != nil {
						v = t.info.Uses[id]
					}
					var shape string
					if v != nil {
						shape = jsonShape(v.Type())
					}
					if shape == "" {
						reject(c, "json.Unmarshal requires &s for a local string, map[string]string or []string (other types can have a different decoding or invoke codec methods)")
						return true
					}
					if v.Parent() == nil || v.Parent() == t.pkg.Scope() {
						reject(c, "json.Unmarshal into a variable of the package or a field (another function or goroutine can see the write)")
						return true
					}
					if shape != "String" && !t.freshJSONCollection(c, id, uses(v), shape, parent) {
						reject(c, "json.Unmarshal requires a fresh local collection unused before decoding; a decoded slice can only be indexed, ranged over or passed to len")
						return true
					}
					// The error is only compared with nil.
					okErr := false
					switch p := parent[c].(type) {
					case *ast.ExprStmt:
						okErr = true
					case *ast.AssignStmt:
						if p.Tok == token.DEFINE && len(p.Lhs) == 1 && len(p.Rhs) == 1 {
							if eid, ok := p.Lhs[0].(*ast.Ident); ok {
								if eid.Name == "_" {
									okErr = true
								} else if ev := t.info.Defs[eid]; ev != nil {
									okErr = true
									for _, use := range uses(ev) {
										b, isBin := parent[use].(*ast.BinaryExpr)
										other := ast.Expr(nil)
										if isBin {
											other = b.Y
											if b.Y == ast.Expr(use) {
												other = b.X
											}
										}
										if !isBin || (b.Op != token.EQL && b.Op != token.NEQ) || !isNil(t.info, other) {
											okErr = false
										}
									}
								}
							}
						}
					}
					if !okErr {
						reject(c, "the error of json.Unmarshal used other than in a comparison with nil (the model has only whether it is nil)")
						return true
					}
					t.json.unmarshal[c] = &stateOp{typ: "Json", method: "Unmarshal" + shape, recv: id, write: true, args: c.Args[:1]}
				}
				return true
			})
		}
	}
}
