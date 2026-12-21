package translate

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// math/big.Int (lean/Go2Lean/BigInt.lean, issues #614 and #615).
//
// A *big.Int is the pointer of the model of Ptr.lean, Option Go2Lean.BigInt,
// with one owner: the checks of pointers reject a second name. The library
// has the operations of go-humanize: big.NewInt, and the methods Set,
// SetInt64, Abs, Add, Sub, Mul, Div, DivMod, Sign, Cmp, IsInt64, Int64 and
// String (issue #449). All others have no model. x.String() and fmt.Sprintf
// with a %d of a *big.Int (bigFormatD) print a nil pointer as <nil>, as Go
// does, and do not dereference it.
//
// A method that writes its receiver (Set, SetInt64, Abs, Add, Sub, Mul, Div,
// DivMod) is an in-out
// call of the receiver, as a write to a slice parameter is (inoutArgs): the
// model takes snapshots of the arguments before it writes, so z.Mul(z, y) and
// z.Mul(x, x) are the same as in Go, and the result of the model is the new
// value of the receiver, which goes back to its place. In Go the method
// returns its receiver, so the result is a second name of the pointer. It is
// therefore accepted only
//   - as a statement (the result is dropped), or
//   - on a receiver that is new, with no other name: new(big.Int).Mul(x, y),
//     (&big.Int{}).Set(x), big.NewInt(n).Div(x, y), or a chain of those.
//
// DivMod writes the remainder in its last argument m, which must be a
// variable that is not the receiver or an operand (Go does not specify the
// result when they share memory). A big.Int value (a variable of the type
// big.Int, not a pointer) is not accepted as a receiver: the method takes its
// address, and a copy of such a value shares the digits of the original.
//
// A nil pointer panics with the nil dereference of Go, in the same cases as
// Go does: the receiver or an operand of a method that reads it. Two cases
// of Go do not panic and the model follows it: z.Set(x) with z == x == nil,
// and x.Cmp(y) with x == y == nil (the code of Go compares the pointers
// first).

// bigMutators are the methods that write the receiver, with the number of
// arguments of the call and of the results.
var bigMutators = map[string]struct{ args, results int }{
	"Set": {1, 1}, "SetInt64": {1, 1}, "Abs": {1, 1}, "Add": {2, 1}, "Sub": {2, 1},
	"Mul": {2, 1}, "Div": {2, 1}, "DivMod": {3, 2},
}

// bigReaders are the methods that read the receiver, with the number of
// arguments.
var bigReaders = map[string]int{"Sign": 0, "IsInt64": 0, "Int64": 0, "Cmp": 1, "String": 0}

// isBigInt tells if ty is big.Int or *big.Int.
func isBigInt(ty types.Type) bool {
	path, name, _ := sysNamed(ty)
	return path == "math/big" && name == "Int"
}

// bigMethod gives the name of the method that c calls, if it is a method of
// math/big.Int.
func (t *translator) bigMethod(c *ast.CallExpr) (name string, sel *ast.SelectorExpr, ok bool) {
	sel, isSel := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !isSel {
		return "", nil, false
	}
	fn := t.callee(c)
	if fn == nil || fn.Pkg() == nil || fn.Pkg().Path() != "math/big" {
		return "", nil, false
	}
	recv := fn.Type().(*types.Signature).Recv()
	if recv == nil || !isBigInt(recv.Type()) {
		return "", nil, false
	}
	return fn.Name(), sel, true
}

// bigMethodOf is bigMethod for a method that the model has.
func (t *translator) bigMethodOf(c *ast.CallExpr) (string, bool) {
	name, _, ok := t.bigMethod(c)
	if !ok {
		return "", false
	}
	_, mut := bigMutators[name]
	_, rd := bigReaders[name]
	return name, mut || rd
}

// bigFresh tells if e is a *big.Int that nothing else has: big.NewInt(n),
// new(big.Int), &big.Int{}, or a method that returns such a receiver.
func (t *translator) bigFresh(e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CallExpr:
		if isPkgFunc(t.info, x, "math/big", "NewInt") {
			return true
		}
		if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
			if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "new" && len(x.Args) == 1 {
				return isBigInt(t.info.Types[x.Args[0]].Type)
			}
		}
		if name, sel, ok := t.bigMethod(x); ok {
			_, mut := bigMutators[name]
			return mut && t.bigFresh(sel.X)
		}
	case *ast.UnaryExpr:
		if cl, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok && x.Op == token.AND && len(cl.Elts) == 0 {
			return isBigInt(t.info.Types[cl].Type)
		}
	}
	return false
}

// bigInout gives the arguments of a call of a method of big.Int that the
// call writes, with the receiver as 0: the receiver unless it is new, and the
// remainder of DivMod.
func (t *translator) bigInout(c *ast.CallExpr) (inout []int, ok bool) {
	name, sel, isBig := t.bigMethod(c)
	if !isBig {
		return nil, false
	}
	if _, mut := bigMutators[name]; !mut {
		return nil, true
	}
	if !t.bigFresh(sel.X) {
		inout = append(inout, 0)
	}
	if name == "DivMod" {
		inout = append(inout, 3)
	}
	return inout, true
}

// checkBig rejects the uses of big.Int that the model does not represent:
// see the comment at the top of this file.
func (f *funcCtx) checkBig(body ast.Node) {
	t := f.t
	if body == nil {
		return
	}
	ast.Inspect(body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if tv, ok := t.info.Types[c.Fun]; ok && tv.IsType() {
			// A conversion to or from a big.Int pointer type: (*big.Int)(nil).
			return true
		}
		name, sel, isBig := t.bigMethod(c)
		if !isBig {
			return true
		}
		_, mut := bigMutators[name]
		_, rd := bigReaders[name]
		if !mut && !rd {
			return true // no model: noModel gives the error
		}
		if s := t.info.Selections[sel]; s != nil && len(s.Index()) > 1 {
			t.unsupported(c, "a promoted "+name+" method of a big.Int")
			return true
		}
		if !t.isPointer(sel.X) {
			t.unsupported(c, name+" on a big.Int value (the method takes its address, and a copy of a big.Int shares its digits with the original: use a *big.Int, such as new(big.Int))")
			return true
		}
		if !mut {
			return true
		}
		if !t.bigFresh(sel.X) {
			if _, stmt := f.parentOf(c).(*ast.ExprStmt); !stmt {
				t.unsupportedShared(c, "the result of "+name+" on a big.Int that is not new: Go returns the receiver itself, so the result would be a second name for the pointer (use it as a statement, or call the method on a new big.Int: new(big.Int)."+name+"(…))", RuleHeap)
				return true
			}
		}
		if name == "DivMod" {
			m, isID := ast.Unparen(c.Args[2]).(*ast.Ident)
			var mo types.Object
			if isID {
				mo = t.info.Uses[m]
			}
			if mo == nil {
				t.unsupported(c.Args[2], "the remainder of DivMod that is not a variable (the model writes the remainder back to a variable)")
				return true
			}
			for _, e := range []ast.Expr{sel.X, c.Args[0], c.Args[1]} {
				if id, ok := ast.Unparen(e).(*ast.Ident); ok && t.info.Uses[id] == mo {
					t.unsupported(c, "DivMod with the remainder "+m.Name+" that is also the receiver or an operand (Go does not specify the result when they share memory: the model requires a separate remainder)")
					return true
				}
			}
		}
		return true
	})
}

// bigNewInt translates big.NewInt(x).
func (f *funcCtx) bigNewInt(c *ast.CallExpr) string {
	return "(some <$> Std.bigNewInt " + atom(f.valueAs(c.Args[0], types.Typ[types.Int64])) + ")"
}

// bigCall translates a call of a method of big.Int that the library has to a
// GoM term, or gives ok false. A reader gives its result. A method that
// writes gives its results, and then the new values of the arguments that it
// writes (bigInout), as a function that writes a slice does.
func (f *funcCtx) bigCall(c *ast.CallExpr) (string, bool) {
	t := f.t
	name, sel, ok := t.bigMethod(c)
	if !ok {
		return "", false
	}
	nargs, mut := bigMutators[name]
	if !mut {
		n, rd := bigReaders[name]
		if !rd || len(c.Args) != n {
			return "", false
		}
		nargs.args = n
	}
	if len(c.Args) != nargs.args {
		return "", false
	}
	const ptr = "Option Go2Lean.BigInt"
	var b strings.Builder
	b.WriteString("(do ")
	let := func(v string, e ast.Expr) {
		fmt.Fprintf(&b, "let %s : %s := %s; ", v, ptr, f.value(e))
	}
	get := func(v string) {
		fmt.Fprintf(&b, "let %sv ← Ptr.get %s; ", v, v)
	}
	// Go evaluates the receiver and then the arguments, and each of them
	// before the method runs; a nil one panics.
	fresh := t.bigFresh(sel.X)
	if !fresh || !mut {
		let("_z", sel.X)
	}
	args := []string{"_a0", "_a1", "_a2"}
	for i, a := range c.Args {
		if name == "SetInt64" {
			fmt.Fprintf(&b, "let %s : Int64 := %s; ", args[i], f.valueAs(a, types.Typ[types.Int64]))
			continue
		}
		let(args[i], a)
	}
	if !mut {
		switch name {
		case "Cmp":
			// x.Cmp(y) with x == y == nil does not dereference.
			b.WriteString("match _z, _a0 with | none, none => pure (0 : Go2Lean.GoInt) | _, _ => do ")
			get("_z")
			get("_a0")
			b.WriteString("Std.bigIntCmp _zv _a0v)")
		case "String":
			// Text accepts a nil pointer: "<nil>".
			b.WriteString("Std.bigIntString _z)")
		default:
			get("_z")
			b.WriteString("Std.bigInt" + name + " _zv)")
		}
		return b.String(), true
	}
	if name == "Set" && !fresh {
		// z.Set(x) with z == x == nil returns nil and does not dereference.
		b.WriteString("match _z, _a0 with | none, none => pure ((none : " + ptr + "), (none : " + ptr + ")) | _, _ => do ")
	}
	if !fresh {
		get("_z")
	}
	for i := range c.Args {
		if name != "SetInt64" {
			get(args[i])
		}
	}
	var res, out []string
	switch name {
	case "DivMod":
		b.WriteString("let (_q, _r) ← Std.bigIntDivMod _a0v _a1v; ")
		res = []string{"some _q", "some _r"}
		if !fresh {
			out = append(out, "some _q")
		}
		out = append(out, "some _r")
	default:
		model := map[string]string{"Set": "Set _a0v", "SetInt64": "SetInt64 _a0", "Abs": "Abs _a0v",
			"Add": "Add _a0v _a1v", "Sub": "Sub _a0v _a1v", "Mul": "Mul _a0v _a1v", "Div": "Div _a0v _a1v"}[name]
		b.WriteString("let _v ← Std.bigInt" + model + "; ")
		res = []string{"some _v"}
		if !fresh {
			out = append(out, "some _v")
		}
	}
	b.WriteString("pure (" + tuple(append(res, out...)) + "))")
	return b.String(), true
}

// containsBigInt tells if a type contains a big.Int: the model Go2Lean.BigInt
// has no DecidableEq, so a structure with one derives only Repr.
func containsBigInt(ty types.Type, seen map[types.Type]bool) bool {
	switch u := ty.(type) {
	case *types.Pointer:
		return containsBigInt(u.Elem(), seen)
	case *types.Slice:
		return containsBigInt(u.Elem(), seen)
	case *types.Array:
		return containsBigInt(u.Elem(), seen)
	case *types.Map:
		return containsBigInt(u.Key(), seen) || containsBigInt(u.Elem(), seen)
	case *types.Named:
		if isBigInt(u) {
			return true
		}
		if seen[u] {
			return false
		}
		seen[u] = true
		defer delete(seen, u)
		return containsBigInt(u.Underlying(), seen)
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if containsBigInt(u.Field(i).Type(), seen) {
				return true
			}
		}
	}
	return false
}
