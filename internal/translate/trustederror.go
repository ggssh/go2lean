package translate

import (
	"go/ast"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// writes tells if the function can write the state.
func (u *stateUse) writes() bool {
	return len(u.eff.writes)+len(u.eff.allocs)+len(u.eff.vars)+len(u.deps) > 0
}

// checkTrustedLate rejects a trusted function whose body can run code after
// the function returns that writes the state or the memory of a result
// (issue #906).
func (f *funcCtx) checkTrustedLate() {
	t := f.t
	u := t.trustedState(f.fd)
	if u == nil {
		return
	}
	what := ""
	switch {
	case u.lateResult:
		what = "the //lean:trusted function " + f.fd.Name.Name + " can write memory that it gives away after it returns, in a goroutine or through a value that the library keeps"
	case u.late && u.writes():
		what = "the //lean:trusted function " + f.fd.Name.Name + " can run code after it returns, and uses the state (the package-level variables that change, or the heap)"
	case u.waited && u.recovers:
		what = "the //lean:trusted function " + f.fd.Name.Name + " can panic before it waits for a goroutine that writes, and the program can go on after the panic (recover or //lean:may_panic)"
	default:
		return
	}
	t.unsupportedFix(f.fd, what,
		what+": the model of a call has no effect after its return (issue #906)",
		"Wait for the goroutine: go2lean sees it for a local sync.WaitGroup w, with w.Add(1) before the go statement, defer w.Done() first in the goroutine, and w.Wait() as a statement of the function body.")
}

// errorCalls are the methods of an error that the translated code, or a
// function of the library that it calls, can call.
var errorCalls = []string{"As", "Error", "Format", "GoString", "Is", "Unwrap"}

// checkTrustedMethods rejects a trusted function that can give a value to the
// translated code whose methods the model has no effect for (issue #905): an
// error, or an interface of the standard library. The model of a call of such
// a method uses only the value. So it is an error if the program has a type
// that can be the value, with a method that uses the state, writes its
// receiver or reads an input.
func (f *funcCtx) checkTrustedMethods() {
	t := f.t
	t.trustedValues(t.funcObj(f.fd), func(ty types.Type, out bool) {
		walkFlow(ty, out, func(ty types.Type, out bool) bool {
			if !out || isTypeParam(ty) || !isError(ty) && t.closedSum(ty) {
				return false
			}
			calls := errorCalls
			if !isError(ty) {
				calls = nil
				i := ty.Underlying().(*types.Interface)
				for k := 0; k < i.NumMethods(); k++ {
					calls = append(calls, i.Method(k).Name())
				}
			}
			why := t.unsafeMethod(ty.Underlying().(*types.Interface), calls)
			if why == "" {
				return false
			}
			what := "the //lean:trusted function " + f.fd.Name.Name + " can give " + types.TypeString(ty, t.qualifier) + " a value of the program whose method " + why
			t.unsupportedFix(f.fd, what,
				what+": the model of a call of the method has only its result, as a function of the value (issue #905)",
				"Change the method so that it only reads its receiver, or do not give the value back.")
			return true
		})
	})
}

// unsafeMethod gives a method with a name in calls, of a type of the program
// that has the methods of i, that uses the state, writes its receiver or reads
// an input, with the reason. It is "" if there is none.
func (t *translator) unsafeMethod(i *types.Interface, calls []string) string {
	why := func(u *stateUse, use memUse) string {
		switch {
		case u == nil:
			return "has no body"
		case u.uses:
			return "uses the state"
		case use&(usedWrite|opaqueWrite) != 0:
			return "can write its receiver"
		case u.input:
			return "reads an input"
		}
		return ""
	}
	// The names decide: the receiver can be generic or a pointer.
	has := func(methods map[string]bool) bool {
		for k := 0; k < i.NumMethods(); k++ {
			if !methods[i.Method(k).Name()] {
				return false
			}
		}
		return true
	}
	own := map[types.Object]map[string]bool{}
	fns := t.allMethods()
	for _, m := range fns {
		if n := recvNamed(m.Type().(*types.Signature)); n != nil {
			if own[n.Obj()] == nil {
				own[n.Obj()] = map[string]bool{}
			}
			own[n.Obj()][m.Name()] = true
		}
	}
	for _, m := range fns {
		n := recvNamed(m.Type().(*types.Signature))
		if n == nil || !slices.Contains(calls, m.Name()) || !t.embeds(n) && !has(own[n.Obj()]) {
			continue
		}
		if w := why(t.stateUses[m], t.paramUse(m, 0)); w != "" {
			return funcKey(m) + " " + w
		}
	}
	// A type of one package can be embedded in a type of another one.
	embeds := map[string]bool{}
	for obj := range t.embeddedTypes() {
		embeds[typeKey(obj)] = true
	}
	for _, p := range t.programImports() {
		maps.Copy(embeds, t.depModelOfPkg(p, posIn(p)).embeds)
	}
	for _, p := range t.programImports() {
		m := t.depModelOfPkg(p, posIn(p))
		methods := map[string]map[string]bool{}
		for key := range m.stateUses {
			if recv, name, ok := strings.Cut(key, "."); ok {
				if methods[recv] == nil {
					methods[recv] = map[string]bool{}
				}
				methods[recv][name] = true
			}
		}
		for key, u := range m.stateUses {
			recv, name, ok := strings.Cut(key, ".")
			if !ok || !slices.Contains(calls, name) || !embeds[p.Path()+"."+recv] && !has(methods[recv]) {
				continue
			}
			if w := why(u, u.recv); w != "" {
				return p.Name() + "." + key + " " + w
			}
		}
	}
	return ""
}

// embeds tells if the package has a struct with the type n, or a pointer to
// it, in an embedded field, or if n has an embedded field: then a value
// can have methods that the declarations of n do not show.
func (t *translator) embeds(n *types.Named) bool {
	if t.embeddedTypes()[n.Origin().Obj()] {
		return true
	}
	st, ok := n.Underlying().(*types.Struct)
	for i := 0; ok && i < st.NumFields(); i++ {
		if st.Field(i).Embedded() {
			return true
		}
	}
	return false
}

// typeKey is the name of the type obj with the path of its package.
func typeKey(obj types.Object) string {
	if obj.Pkg() == nil {
		return obj.Name()
	}
	return obj.Pkg().Path() + "." + obj.Name()
}

// embeddedTypes gives the types of the embedded fields of the package.
func (t *translator) embeddedTypes() map[types.Object]bool {
	if t.embedFields == nil {
		t.embedFields = map[types.Object]bool{}
		for _, f := range t.files {
			ast.Inspect(f, func(x ast.Node) bool {
				e, ok := x.(*ast.StructType)
				if !ok {
					return true
				}
				st, _ := t.typeOf(e).(*types.Struct)
				for i := 0; st != nil && i < st.NumFields(); i++ {
					if !st.Field(i).Embedded() {
						continue
					}
					ty := types.Unalias(st.Field(i).Type())
					if p, ok := ty.(*types.Pointer); ok {
						ty = types.Unalias(p.Elem())
					}
					if m, ok := ty.(*types.Named); ok {
						t.embedFields[m.Origin().Obj()] = true
					}
				}
				return true
			})
		}
	}
	return t.embedFields
}
