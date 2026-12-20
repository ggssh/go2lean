package translate

import (
	"go/ast"
	"go/token"
	"go/types"
)

// net.IP, net.IPMask and net.IPNet (issues #604, #608).
//
// The models (lean/Go2Lean/NetIP.lean, NetIPText.lean, NetCIDR.lean) have a
// net.IP and a net.IPMask as a Slice UInt8: the bytes, not the backing array,
// and not the difference between a nil and an empty slice. So that Go cannot
// tell the difference either, the translator takes only the uses in which the
// bytes are the whole story:
//
//   - An IP, an IPMask or an IPNet is made only by the models (ParseIP,
//     To4, IPv4Mask, ParseCIDR) or is a parameter, a result or a field. No
//     literal, no conversion to or from another type (except string(ip),
//     which copies), no make or new, no pointer to an IP or an IPMask.
//   - Nothing writes it: no ip[i] = x, no write to the field of an IPNet,
//     no copy or append into it, no slice expression (the result of To4, a
//     slice expression and the argument all share one array in Go, and the
//     model has copies: a write would be seen through one in Go and not in
//     the model), and no call that writes it.
//   - ip == nil and ip != nil only where an empty IP is always the nil one:
//     the result of ParseIP or To4, or a local variable that only gets such
//     values or nil. A parameter can be an empty IP that is not nil (net.IP{})
//     and Go tells them apart.
//
// The error of ParseCIDR is a new *net.ParseError each time: the translator
// compares errors with nil and with sentinels only (expr.go), so its identity
// is not observable.

// isNetBytes tells if ty is net.IP or net.IPMask (not a pointer to one).
func isNetBytes(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "net" && (name == "IP" || name == "IPMask") && !ptr
}

// isNetBytesPtr tells if ty is *net.IP or *net.IPMask.
func isNetBytesPtr(ty types.Type) bool {
	path, name, ptr := sysNamed(ty)
	return path == "net" && (name == "IP" || name == "IPMask") && ptr
}

// isNetIPNet tells if ty is net.IPNet or *net.IPNet.
func isNetIPNet(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "net" && name == "IPNet"
}

// byteSlice tells if ty is a slice of bytes (of any name).
func byteSlice(ty types.Type) bool {
	s, ok := ty.Underlying().(*types.Slice)
	if !ok {
		return false
	}
	b, ok := s.Elem().Underlying().(*types.Basic)
	return ok && b.Kind() == types.Uint8
}

// netIPSource tells if e is a call whose result is nil exactly when it is
// empty: net.ParseIP and net.IP.To4 (both return nil, never an empty slice
// that is not nil).
func (t *translator) netIPSource(e ast.Expr) bool {
	c, ok := ast.Unparen(e).(*ast.CallExpr)
	if !ok {
		return false
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "net" {
		return false
	}
	if fn.Type().(*types.Signature).Recv() == nil {
		return fn.Name() == "ParseIP"
	}
	return fn.Name() == "To4" && isNetBytes(fn.Type().(*types.Signature).Recv().Type())
}

// netNilOK tells if a comparison of e with nil is exact in the model: e is
// the result of ParseIP or To4, or a local variable of the function (not a
// parameter, a result or a variable of the package, and not captured by a
// literal) that has only such values or nothing assigned.
func (f *funcCtx) netNilOK(e ast.Expr) bool {
	t := f.t
	if t.netIPSource(e) {
		return true
	}
	id, ok := ast.Unparen(e).(*ast.Ident)
	if !ok || f.fd == nil || f.fd.Body == nil {
		return false
	}
	v, ok := t.info.Uses[id].(*types.Var)
	if !ok || v.IsField() || v.Parent() == nil || v.Parent() == t.pkg.Scope() || !isNetBytes(v.Type()) {
		return false
	}
	// A parameter or a result is not a local of the body.
	if !(v.Pos() > f.fd.Body.Lbrace && v.Pos() < f.fd.Body.Rbrace) {
		return false
	}
	good := true
	ast.Inspect(f.fd.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			// A closure can write the variable at any time.
			ast.Inspect(n.Body, func(m ast.Node) bool {
				if i, ok := m.(*ast.Ident); ok && t.info.Uses[i] == v {
					good = false
				}
				return true
			})
			return false
		case *ast.AssignStmt:
			for i, l := range n.Lhs {
				li, ok := ast.Unparen(l).(*ast.Ident)
				if !ok || (t.info.Uses[li] != v && t.info.Defs[li] != v) {
					continue
				}
				if len(n.Lhs) != len(n.Rhs) {
					// A call with two results: ip, err := g() is none of the sources.
					good = false
				} else if !t.netIPSource(n.Rhs[i]) {
					good = false
				}
			}
		case *ast.ValueSpec:
			for i, nm := range n.Names {
				if t.info.Defs[nm] != v {
					continue
				}
				if len(n.Values) == 0 {
					continue // the zero value is nil
				}
				if len(n.Values) != len(n.Names) || !t.netIPSource(n.Values[i]) {
					good = false
				}
			}
		case *ast.RangeStmt:
			for _, k := range []ast.Expr{n.Key, n.Value} {
				if ki, ok := k.(*ast.Ident); ok && (t.info.Uses[ki] == v || t.info.Defs[ki] == v) {
					good = false
				}
			}
		}
		return true
	})
	return good
}

// checkNetValues applies the rules above to the declarations of the package.
func (t *translator) checkNetValues() {
	if t.pkg == nil {
		return
	}
	uses := false
	for _, imp := range t.pkg.Imports() {
		if imp.Path() == "net" {
			uses = true
		}
	}
	if !uses {
		return
	}
	for _, file := range t.files {
		for _, d := range file.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok && fd.Doc != nil && docHas(fd.Doc, "//lean:trusted") {
				continue
			}
			t.checkNetNode(d, nil)
		}
	}
}

// netInvolved tells if a type is one of the net types of this file.
func netInvolved(ty types.Type) bool {
	return isNetBytes(ty) || isNetBytesPtr(ty) || isNetIPNet(ty)
}

func (t *translator) checkNetNode(root ast.Node, sig *types.Signature) {
	typ := func(e ast.Expr) types.Type {
		if tv, ok := t.info.Types[e]; ok {
			return tv.Type
		}
		return nil
	}
	convBad := func(from, to types.Type) bool {
		if from == nil || to == nil || types.Identical(from, to) {
			return false
		}
		return (isNetBytes(from) && byteSlice(to)) || (isNetBytes(to) && byteSlice(from))
	}
	// writeThrough tells if the place l writes the bytes or the fields of a
	// net value (and not only rebinds a variable of the type).
	var writeThrough func(l ast.Expr, top bool) bool
	writeThrough = func(l ast.Expr, top bool) bool {
		var inner ast.Expr
		switch x := ast.Unparen(l).(type) {
		case *ast.IndexExpr:
			inner = x.X
		case *ast.SliceExpr:
			inner = x.X
		case *ast.SelectorExpr:
			if s, ok := t.info.Selections[x]; !ok || s.Kind() != types.FieldVal {
				return false
			}
			inner = x.X
		case *ast.StarExpr:
			inner = x.X
		default:
			return false
		}
		if it := typ(inner); it != nil && netInvolved(it) {
			return true
		}
		return writeThrough(inner, false)
	}
	reject := func(n ast.Node, what string) {
		t.unsupportedFix(n, "net.IP "+what, what,
			"The model has a net.IP, a net.IPMask and a net.IPNet as bytes, and only reads them: make them with net.ParseIP, net.IPv4Mask or net.ParseCIDR, and read them (issue #608)")
	}
	ast.Inspect(root, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			if tv, ok := t.info.Types[n]; ok {
				if s, ok := tv.Type.(*types.Signature); ok {
					t.checkNetNode(n.Body, s)
				}
			}
			return false
		case *ast.FuncDecl:
			if n.Body == nil {
				return false
			}
			if obj, ok := t.info.Defs[n.Name].(*types.Func); ok {
				t.checkNetNode(n.Body, obj.Type().(*types.Signature))
			}
			// The parameters and results: a pointer to an IP.
			for _, fl := range []*ast.FieldList{n.Type.Params, n.Type.Results} {
				if fl != nil {
					for _, fld := range fl.List {
						t.checkNetNode(fld.Type, nil)
					}
				}
			}
			return false
		case *ast.CompositeLit:
			if ty := typ(n); ty != nil {
				var want func(i int, el ast.Expr) types.Type
				switch u := ty.Underlying().(type) {
				case *types.Struct:
					want = func(i int, el ast.Expr) types.Type {
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							if k, ok := kv.Key.(*ast.Ident); ok {
								for j := 0; j < u.NumFields(); j++ {
									if u.Field(j).Name() == k.Name {
										return u.Field(j).Type()
									}
								}
							}
							return nil
						}
						if i < u.NumFields() {
							return u.Field(i).Type()
						}
						return nil
					}
				case *types.Slice:
					want = func(int, ast.Expr) types.Type { return u.Elem() }
				case *types.Array:
					want = func(int, ast.Expr) types.Type { return u.Elem() }
				case *types.Map:
					want = func(int, ast.Expr) types.Type { return u.Elem() }
				}
				if want != nil {
					for i, el := range n.Elts {
						v := el
						if kv, ok := el.(*ast.KeyValueExpr); ok {
							v = kv.Value
						}
						if convBad(typ(v), want(i, el)) {
							reject(v, "an element of type "+types.TypeString(typ(v), t.qualifier)+" for the type "+types.TypeString(want(i, el), t.qualifier)+" (the two share the slice)")
						}
					}
				}
			}
			if ty := typ(n); ty != nil && (isNetBytes(ty) || isNetIPNet(ty)) {
				reject(n, "a composite literal of "+types.TypeString(ty, t.qualifier)+" (it would make an empty value that is not nil, or share a slice that the program can write)")
			}
		case *ast.CallExpr:
			if tv, ok := t.info.Types[n.Fun]; ok && tv.IsType() && len(n.Args) == 1 {
				to, from := tv.Type, typ(n.Args[0])
				if from != nil && !types.Identical(from, to) && (isNetBytes(to) || isNetBytes(from) || isNetIPNet(to)) {
					if b, ok := to.Underlying().(*types.Basic); !(ok && b.Kind() == types.String && isNetBytes(from)) {
						reject(n, "a conversion from "+types.TypeString(from, t.qualifier)+" to "+types.TypeString(to, t.qualifier)+" (a conversion shares the slice, and the model has copies)")
					}
				}
				return true
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
				if _, ok := t.info.Uses[id].(*types.Builtin); ok && len(n.Args) > 0 {
					switch id.Name {
					case "copy", "append":
						if at := typ(n.Args[0]); at != nil && isNetBytes(at) {
							reject(n, id.Name+" into a net.IP or net.IPMask (a write to a slice that the result of To4 can share)")
						}
					case "make", "new":
						if at := typ(n.Args[0]); at != nil && (isNetBytes(at) || isNetIPNet(at)) {
							reject(n, id.Name+" of "+types.TypeString(at, t.qualifier))
						}
					}
				}
				return true
			}
			for _, a := range t.inoutArgs(n) {
				if at := typ(a); at != nil && netInvolved(at) {
					reject(a, "a call that writes a net.IP, net.IPMask or net.IPNet argument")
				}
			}
			if cs, ok := typ(n.Fun).(*types.Signature); ok {
				// A callee of the standard library reads its argument or has a
				// model of its own (an alias result is checked by aliasCall).
				if fn := t.callee(n); fn == nil || fn.Pkg() == t.pkg {
					for i, a := range n.Args {
						if i < cs.Params().Len() && !cs.Variadic() && convBad(typ(a), cs.Params().At(i).Type()) {
							reject(a, "an argument of type "+types.TypeString(typ(a), t.qualifier)+" for a parameter of type "+types.TypeString(cs.Params().At(i).Type(), t.qualifier)+" (the two share the slice)")
						}
					}
				}
			}
		case *ast.SliceExpr:
			if at := typ(n.X); at != nil && isNetBytes(at) {
				reject(n, "a slice expression of a net.IP or net.IPMask (it shares the array)")
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				if at := typ(n.X); at != nil && (isNetBytes(at) || isNetIPNet(at)) {
					reject(n, "the address of a net.IP, net.IPMask or net.IPNet")
				}
				if writeThrough(n.X, true) {
					reject(n, "the address of an element or field of a net value")
				}
			}
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				if writeThrough(l, true) {
					reject(l, "a write to an element or a field of a net.IP, net.IPMask or net.IPNet")
				}
			}
			if len(n.Lhs) == len(n.Rhs) {
				for i, l := range n.Lhs {
					if n.Tok == token.ASSIGN && convBad(typ(l), typ(n.Rhs[i])) {
						reject(l, "an assignment between a net.IP or net.IPMask and a []byte (the two share the slice)")
					}
				}
			}
		case *ast.IncDecStmt:
			if writeThrough(n.X, true) {
				reject(n.X, "a write to an element or a field of a net.IP, net.IPMask or net.IPNet")
			}
		case *ast.RangeStmt:
			for _, l := range []ast.Expr{n.Key, n.Value} {
				if l != nil && n.Tok == token.ASSIGN && writeThrough(l, true) {
					reject(l, "a write to an element or a field of a net.IP, net.IPMask or net.IPNet")
				}
			}
		case *ast.ReturnStmt:
			if sig != nil && len(n.Results) == sig.Results().Len() {
				for i, r := range n.Results {
					if convBad(typ(r), sig.Results().At(i).Type()) {
						reject(r, "a result of type "+types.TypeString(typ(r), t.qualifier)+" for the type "+types.TypeString(sig.Results().At(i).Type(), t.qualifier)+" (the two share the slice)")
					}
				}
			}
		case *ast.ValueSpec:
			if n.Type != nil && len(n.Values) == len(n.Names) {
				for i, v := range n.Values {
					if convBad(typ(v), typ(n.Type)) {
						reject(v, "an initial value that is a []byte for a net.IP or net.IPMask (or the reverse): the two share the slice")
					}
					_ = i
				}
			}
		}
		if e, ok := n.(ast.Expr); ok {
			if ty := typ(e); ty != nil && isNetBytesPtr(ty) {
				reject(e, "a pointer to a net.IP or net.IPMask")
				return false
			}
		}
		return true
	})
}
