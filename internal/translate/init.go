package translate

import (
	"fmt"
	"go/ast"
	"go/types"
	"path/filepath"
	"strings"
)

// Init functions (issue #69).
//
// Go gives each package-level variable its initial value, then runs the
// init functions of the package in the order of the source. A variable that
// an init function writes, and that no other function writes, is a table:
// after the init functions it does not change. Its value in the model is the
// result of the init functions:
//
//	def init_1 (table : T) : GoM T := do …           -- one for each init
//	def initVars : GoM T := do                       -- all of them, in order
//	  let table : T := <initial value>
//	  let r1 ← init_1 table
//	  pure r1
//	def table : T := (GoM.valueD initVars <zero>)
//
// Each init function takes the variables that the init functions write and
// gives their new values, as a function gives the parameters that it writes
// (the in-out parameters). A function of the package that reads the table
// reads the definition, as it reads a lookup table.
//
// If an init function panics or exits (or loops forever), Go stops before
// any function of the package runs: no run of a function of the package
// sees the table. The model then gives the zero values, which no run can
// contradict. So a proof about a function that reads a table holds for each
// run of Go, also when an init function fails. The differential test checks
// that the values are the same as in Go.

// initSection translates the init functions, and the variables that they
// write. It comes after the other package-level variables, which the init
// functions can read.
func (t *translator) initSection(inits []*ast.FuncDecl) string {
	var objs []types.Object
	for _, vs := range t.initSpecs {
		for _, n := range vs.Names {
			objs = append(objs, t.info.Defs[n])
		}
	}
	t.stateInit = map[types.Object]string{}
	if len(inits) == 0 && len(objs) == 0 {
		return ""
	}
	var b strings.Builder
	var names []string
	for i, fd := range inits {
		obj := t.info.Defs[fd.Name]
		name := t.initName(fmt.Sprintf("init_%d", i+1))
		var text string
		if t.scope.dropped[obj] || !t.attempt(obj, fd, func() { text = t.initFunc(fd, name, objs) }) {
			// An init function that is not translated uses nothing
			// reachable (see newScope): the variables that it uses are
			// left out too, and the others do not depend on it (if it
			// panics, no function of the package runs).
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok && t.initWritten[t.info.Uses[id]] {
					t.drop(t.info.Uses[id], t.fset.Position(fd.Pos()), "an init function that writes it is left out")
				}
				return true
			})
			continue
		}
		b.WriteString("\n")
		b.WriteString(text)
		names = append(names, name)
	}
	if len(objs) == 0 {
		return b.String()
	}
	// The variables, with their initial values, then each init function.
	// The variables that a function changes are here too (issue #134): the
	// init functions can read and write them, and their values after the
	// init functions are the initial values of their fields of Mem.
	f := &funcCtx{t: t, names: map[types.Object]string{}, usedNames: map[string]bool{}, mut: map[types.Object]bool{}, pure: true}
	var types_, zeros, cur []string
	for _, o := range objs {
		types_ = append(types_, t.leanType(o.Type(), t.initSpecs[0]))
		if isIOReader(o.Type()) {
			// The zero value is only the value that a failed init leaves, and
			// then no function runs. The model has no nil io.Reader, so a
			// declaration with no value (a nil reader) is an error.
			if !t.readerHasValue(o) {
				zeros = append(zeros, t.unsupported(t.initSpecs[0], "a package-level io.Reader with no declared value (it is nil, and the model has no nil io.Reader)"))
			} else {
				zeros = append(zeros, "(default : Go2Lean.Reader)")
			}
			continue
		}
		zeros = append(zeros, t.zero(o.Type(), t.initSpecs[0]))
	}
	resultType := tuple(types_)
	if len(types_) > 1 {
		resultType = strings.Join(types_, " × ")
	}
	all := t.initName("initVars")
	if len(t.stateVars) > 0 {
		fmt.Fprintf(&b, "\n/-- The package-level variables that the init functions or other functions\nwrite: their initial values, and then each init function, in the order of\nthe source. -/\n")
	} else {
		fmt.Fprintf(&b, "\n/-- The package-level variables that the init functions write: their\ninitial values, and then each init function, in the order of the source. -/\n")
	}
	fmt.Fprintf(&b, "def %s : GoM %s := do\n", all, atom(resultType))
	k := 0
	for _, vs := range t.initSpecs {
		for i, n := range vs.Names {
			o := t.info.Defs[n]
			value := zeros[k]
			if len(vs.Values) > 0 {
				value = strip(f.valueAs(vs.Values[i], o.Type()))
			}
			v := fmt.Sprintf("v%d", k)
			fmt.Fprintf(&b, "  let %s : %s := %s\n", v, types_[k], value)
			cur = append(cur, v)
			k++
		}
	}
	for i, name := range names {
		r := fmt.Sprintf("r%d", i+1)
		fmt.Fprintf(&b, "  let %s ← %s %s\n", r, name, strings.Join(cur, " "))
		cur = cur[:0]
		for j := range objs {
			cur = append(cur, r+proj(j, len(objs)))
		}
	}
	fmt.Fprintf(&b, "  pure %s\n", tuple(cur))

	for j, o := range objs {
		if t.scope.dropped[o] {
			continue
		}
		if t.isStateObj(o) {
			// A variable that a function changes (issue #134): the initial
			// value of its field of Mem (memDecl).
			t.stateInit[o] = fmt.Sprintf("%s := (GoM.valueD %s %s)%s", types_[j], all, tuple(zeros), proj(j, len(objs)))
			continue
		}
		fmt.Fprintf(&b, "\n/-- `var %s`: its value after the init functions (zero if one fails, and then no\nfunction of the package runs). -/\n", o.Name())
		fmt.Fprintf(&b, "def %s : %s :=\n  (GoM.valueD %s %s)%s\n", leanName(o.Name()), types_[j], all, tuple(zeros), proj(j, len(objs)))
	}
	return b.String()
}

// initName gives a Lean name for a definition that go2lean makes for the
// init functions: base, with primes if the package has that name.
func (t *translator) initName(base string) string {
	n := base
	for t.pkg.Scope().Lookup(n) != nil || t.funcNames[n] {
		n += "'"
	}
	return n
}

// initFunc translates an init function: a function of the variables that
// the init functions write, which gives their new values.
func (t *translator) initFunc(fd *ast.FuncDecl, name string, objs []types.Object) string {
	t.initUses(fd)
	sig := t.info.Defs[fd.Name].Type().(*types.Signature)
	f := &funcCtx{
		t:          t,
		fd:         fd,
		sig:        sig,
		names:      map[types.Object]string{},
		usedNames:  map[string]bool{},
		mut:        map[types.Object]bool{},
		paramNames: map[types.Object]string{},
	}
	for n := range t.funcNames {
		f.usedNames[leanName(n)] = true
	}
	var params, binders, resTypes []string
	for i, o := range objs {
		n := f.declare(o, o.Name(), i)
		params = append(params, n)
		ty := t.leanType(o.Type(), fd)
		binders = append(binders, fmt.Sprintf("(%s : %s)", n, ty))
		resTypes = append(resTypes, ty)
	}
	f.inout = objs
	resultType := "Unit"
	switch len(resTypes) {
	case 0:
	case 1:
		resultType = resTypes[0]
	default:
		resultType = "(" + strings.Join(resTypes, " × ") + ")"
	}

	f.findMutable()
	f.checkAliasing()
	f.checkParamWrites(fd.Body, nil)
	f.checkFlags()
	if !f.trusted {
		f.t.checkFmtHooks(f.fd.Body)
		f.t.checkHandOut(f.fd.Body)
	}
	f.t.stateCopies(fd.Body)
	f.checkBig(fd.Body)
	f.checkAppendRet()

	for i, o := range objs {
		if f.mut[o] {
			n := f.declare(o, o.Name(), i)
			f.line(1, fmt.Sprintf("let mut %s := %s", n, params[i]))
		}
	}
	f.block(fd.Body.List, 1)
	if !terminates(fd.Body.List) {
		f.runDeferred(1)
	}
	if len(objs) > 0 {
		f.line(1, "return "+tuple(f.inoutValues()))
	} else {
		f.line(1, "pure ()")
	}

	var b strings.Builder
	pos := t.fset.Position(fd.Pos())
	fmt.Fprintf(&b, "/-- `func init()` (%s:%d) -/\n", filepath.Base(pos.Filename), pos.Line)
	fmt.Fprintf(&b, "def %s", name)
	for _, bd := range binders {
		b.WriteString(" " + bd)
	}
	fmt.Fprintf(&b, " : GoM %s := do\n", atom(resultType))
	b.WriteString(f.b.String())
	return b.String()
}

// initUses checks that an init function uses no function or method of the
// package: their definitions come after the variables in the model, and
// they can read the variables that the init functions write, before the
// init functions end.
func (t *translator) initUses(fd *ast.FuncDecl) {
	ast.Inspect(fd.Body, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok {
			return true
		}
		if fn, ok := t.info.Uses[id].(*types.Func); ok && fn.Pkg() == t.pkg {
			t.unsupportedIn(id, "an init function that uses a function or a method of the package", issueInit)
		}
		return true
	})
}

// readerHasValue tells if the package-level variable o has a declared value.
func (t *translator) readerHasValue(o types.Object) bool {
	for _, vs := range t.initSpecs {
		for i, n := range vs.Names {
			if t.info.Defs[n] == o {
				return i < len(vs.Values)
			}
		}
	}
	return false
}
