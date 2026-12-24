package diff

import (
	"fmt"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// A Refutation is the result of go2lean refute: one input of a function,
// run in the Lean model and in Go, and the theorem that the contract of the
// function is false for that input.
type Refutation struct {
	Func string // the Lean name of the function
	Call string // the call, with the inputs as Go prints them

	// Requires tells if the input meets the requires lines of the contract.
	// If it does not, the input is not a counterexample, and the model is
	// not run.
	Requires bool
	// Lean is the result of the model, or "panic: <message>".
	Lean      string
	LeanPanic bool
	// Holds tells if the contract holds for the input: the model returns a
	// value for which the ensures lines are true (or it panics, and the
	// contract has //lean:may_panic).
	Holds bool
	// Go is the result of the Go function, or "panic: <message>".
	Go      string
	GoPanic bool

	// Theorem is the Lean file with the theorem ¬ F.spec, if the input is a
	// counterexample. Proved tells if Lean checked it, with Tactic; else
	// ProofError is the output of Lean.
	Theorem    string
	Proved     bool
	Tactic     string
	ProofError string
	// Axioms are the axioms that the proof of the theorem uses, as
	// #print axioms gives them, if Proved. A proof by decide uses none or
	// the axioms of Lean's logic (propext, Classical.choice, Quot.sound); a
	// proof by native_decide also uses axioms that trust the compiled code
	// (in Lean 4.36, one of its own for each use,
	// F.refuted._native.native_decide.ax_…; earlier, Lean.ofReduceBool). A
	// proof that uses any other axiom (a trusted contract, sorry) is not a
	// refutation.
	Axioms []string

	// Placeholders are the models whose Lean value is not Go's that the
	// compiled model reached for the input (issue #144): an opaque value
	// that the proofs do not know (time.ParseDuration, a float conversion
	// out of range, a trusted function) or a stand-in (the order of a map).
	// Their compiled code is Go2Lean.placeholder, which prints them. The
	// compiled result is then not Go's, so it decides nothing: Holds is
	// false, and only the kernel (decide) can prove the theorem. Undecided
	// tells that it could not.
	Placeholders []string
	Undecided    bool
}

// placeholderLine starts the line that Go2Lean.placeholder prints.
const placeholderLine = "GO2LEAN-PLACEHOLDER "

// placeholdersIn gives the placeholders that the output of Lean names,
// sorted, with no duplicates.
func placeholdersIn(out string) []string {
	seen := map[string]bool{}
	var names []string
	for _, l := range strings.Split(out, "\n") {
		if name, ok := strings.CutPrefix(strings.TrimSpace(l), placeholderLine); ok && !seen[name] {
			seen[name] = true
			names = append(names, name)
		}
	}
	sort.Strings(names)
	return names
}

// leanAxioms are the axioms that a refutation can use: those of Lean's
// logic, and those of native_decide, which trust the compiled code.
var leanAxioms = map[string]bool{
	"propext": true, "Classical.choice": true, "Quot.sound": true,
	"Lean.ofReduceBool": true, "Lean.trustCompiler": true,
}

// axiomsRe reads the output of #print axioms.
var axiomsRe = regexp.MustCompile(`(?s)depends on axioms: \[(.*?)\]`)

// axiomsIn gives the axioms that #print axioms lists in out, and whether
// it printed them.
func axiomsIn(out string) ([]string, bool) {
	if strings.Contains(out, "does not depend on any axioms") {
		return []string{}, true
	}
	m := axiomsRe.FindStringSubmatch(out)
	if m == nil {
		return nil, false
	}
	var axs []string
	for _, a := range strings.Split(m[1], ",") {
		if a = strings.TrimSpace(a); a != "" {
			axs = append(axs, a)
		}
	}
	return axs, true
}

// Refute runs the function name of the package in dir on the inputs args
// (Go literals, one for each parameter, with the receiver first), in Go and
// in the Lean model, and proves that its contract is false for them.
// leanDir is the Lake project of the module, where the generated module of
// the package is built.
//
// A parameter that is a pointer to a //lean:heap type is nil, &T{…} (a new
// node, whose pointer fields can be &T{…} too), or the name of one of cells,
// which are "name=&T{…}" and make the nodes that two pointers share (issue
// #327). The initial heap is the nodes, and the theorem is about it.
func Refute(dir, name string, args []string, leanDir string, cells ...string) (*Refutation, error) {
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		return nil, err
	}
	// Refute makes text with testPkg up to its end, the Lean and Go runs
	// included.
	testPkgMu.Lock()
	defer testPkgMu.Unlock()
	setTestPkg(res)
	var fn *translate.Func
	var names []string
	for i := range res.Funcs {
		names = append(names, res.Funcs[i].Name)
		if res.Funcs[i].Name == name {
			fn = &res.Funcs[i]
		}
	}
	if fn == nil {
		return nil, fmt.Errorf("package %s has no function %s that go2lean translates (a method is T.M); it has: %s",
			res.Package.Name(), name, strings.Join(names, ", "))
	}
	if fn.Lifted != "" {
		return nil, fmt.Errorf("%s is a function literal in %s, which Go cannot call by a name: refute the contract of %s", name, fn.Lifted, fn.Lifted)
	}
	if fn.Trusted {
		return nil, fmt.Errorf("%s is trusted (//lean:trusted): it has no model to run", name)
	}
	sig := fn.Obj.Type().(*types.Signature)
	if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
		return nil, fmt.Errorf("%s is generic: go2lean refute takes a function with no type parameters", name)
	}
	// The initial heap: the nodes that the pointer arguments reach. A
	// function whose contract reads the heap runs from it too, from the empty
	// one when it has no pointer argument.
	lc := &litConv{scn: &heapScenario{lit: true}, at: fn.Obj.Pos()}
	for _, d := range cells {
		if err := lc.declare(res.Package, d); err != nil {
			return nil, err
		}
	}
	vals, err := refuteArgs(res.Package, name, sig, args, lc)
	if err != nil {
		return nil, err
	}
	_, _, hasPtr := heapPtrs(*fn)
	var scn *heapScenario
	if hasPtr || len(cells) > 0 || fn.HeapContract {
		if fn.Input {
			return nil, fmt.Errorf("%s reads an input and uses the heap: go2lean refute does not make a heap for it yet (issue #327)", name)
		}
		if len(fn.Defs) > 0 {
			return nil, fmt.Errorf("the contract of %s calls the //lean:def definition %s, a Prop that Lean cannot decide: go2lean refute cannot check it", name, strings.Join(fn.Defs, ", "))
		}
		scn = lc.scn
		scn.showArgs(vals)
	}
	r := &Refutation{Func: name, Call: callStringAs(*fn, vals, true)}

	// Lean: the requires lines, the result and the ensures lines.
	out, err := runLeanFile(leanDir, leanEvalFile(res, *fn, vals, scn), true)
	if err != nil {
		return nil, err
	}
	lines := map[string]string{}
	for _, l := range strings.Split(out, "\n") {
		if k, v, ok := strings.Cut(l, " "); ok {
			lines[k] = v
		}
	}
	r.Placeholders = placeholdersIn(out)
	r.Requires = lines["PRE"] == "true"
	if !r.Requires && r.Placeholders == nil {
		return r, nil
	}
	r.Lean = lines["RESULT"]
	switch {
	case !r.Requires:
	case lines["POST"] != "":
		r.Holds = lines["POST"] == "true"
	case has(lines, "PANIC") || has(lines, "EXIT"):
		r.LeanPanic = true
		r.Holds = fn.MayPanic
		if m, ok := lines["PANIC"]; ok {
			r.Lean = "panic: " + strings.Replace(m, translate.StopPrefix, "", 1)
		} else {
			r.Lean = "exit " + lines["EXIT"]
		}
	default:
		return nil, fmt.Errorf("lean printed no result:\n%s", out)
	}

	// Go.
	var goTest strings.Builder
	fmt.Fprintf(&goTest, "package %s\n\nimport (\n\t\"bytes\"\n\t\"fmt\"\n\t\"math\"\n\t\"strings\"\n\t\"testing\"\n\t\"time\"\n)\n\n", res.Package.Name())
	body := goHelpers + goShowHelper + goHeapHelpers(res) + goRefuteHelper +
		fmt.Sprintf("func TestGo2LeanDiff(t *testing.T) {\n\tgo2leanRefute(func() string {\n%s\t})\n}\n", goCall(*fn, vals, nil, scn))
	goTest.WriteString(goDepImports(body))
	goTest.WriteString(body)
	goOut, err := runGo(dir, goTest.String(), nil)
	if err != nil {
		return nil, err
	}
	if m, ok := goOut[1]; ok {
		r.Go, r.GoPanic = "panic: "+m, true
	} else {
		r.Go = goOut[0]
	}

	tactics := []string{"decide", "native_decide"}
	if r.Placeholders != nil {
		// The compiled result is that of a stand-in, not Go's (issue #144):
		// it decides nothing, and native_decide, which runs the same code,
		// would prove a theorem about the stand-in. The kernel cannot open
		// an opaque definition, so a proof by decide does not depend on
		// one.
		r.Holds = false
		tactics = tactics[:1]
	} else if r.Holds {
		return r, nil
	}
	// The theorem: decide evaluates the model in the kernel. If it cannot
	// (most loops), native_decide runs the compiled model, as run-diff does.
	for _, tactic := range tactics {
		r.Theorem = theoremFile(res, *fn, vals, r, tactic, scn)
		out, err := runLeanFile(leanDir, r.Theorem, false)
		if err != nil {
			r.ProofError = out
			continue
		}
		if ps := placeholdersIn(out); ps != nil {
			// native_decide ran a placeholder: not a proof about Go.
			r.Placeholders = ps
			r.ProofError = "the compiled model reaches " + strings.Join(ps, ", ") + ", whose value is not Go's\n"
			continue
		}
		axs, ok := axiomsIn(out)
		if !ok {
			r.ProofError = "#print axioms printed no axioms:\n" + out
			continue
		}
		var other []string
		for _, a := range axs {
			// native_decide of Lean 4.36 states the result of the compiled
			// code as an axiom of its own for each use.
			if !leanAxioms[a] && !strings.HasPrefix(a, fn.Name+".refuted._native.native_decide.") &&
				!strings.HasPrefix(a, res.Namespace+"."+fn.Name+".refuted._native.native_decide.") {
				other = append(other, a)
			}
		}
		if other != nil {
			r.ProofError = "the proof uses the axioms " + strings.Join(other, ", ") + ", which are not Lean's\n"
			continue
		}
		r.Proved, r.Tactic, r.ProofError, r.Axioms = true, tactic, "", axs
		r.Theorem = theoremFile(res, *fn, vals, r, tactic, scn)
		return r, nil
	}
	r.Undecided = r.Placeholders != nil
	return r, nil
}

func has(m map[string]string, k string) bool {
	_, ok := m[k]
	return ok
}

// refuteArgs reads the arguments of the function. The arguments of a ...
// parameter are its elements, as in a Go call.
func refuteArgs(pkg *types.Package, name string, sig *types.Signature, args []string, lc *litConv) ([]value, error) {
	params := allParams(sig)
	var ps []string
	for _, p := range params {
		ps = append(ps, types.TypeString(p.Type(), messageQualifier))
	}
	n := len(params)
	if sig.Variadic() {
		n--
	}
	if len(args) < n || (!sig.Variadic() && len(args) > n) {
		recv := ""
		if sig.Recv() != nil {
			recv = ", the receiver first"
		}
		return nil, fmt.Errorf("%s takes %d arguments%s (%s), and the command has %d", name, len(params), recv, strings.Join(ps, ", "), len(args))
	}
	var vals []value
	for i, p := range params {
		if n := translate.HeapPtrElem(p.Type()); n != nil {
			if why := heapInputWhy(n); why != "" {
				return nil, fmt.Errorf("go2lean refute cannot make a node for parameter %s of %s: %s", p.Name(), name, why)
			}
		} else if !supportedPtr(p.Type(), true, true) {
			return nil, fmt.Errorf("go2lean refute cannot make a value of type %s (parameter %s of %s)", ps[i], p.Name(), name)
		}
		if sig.Variadic() && i == len(params)-1 {
			sl := p.Type().(*types.Slice)
			var es []value
			for _, a := range args[i:] {
				v, err := lc.read(pkg, a, sl.Elem())
				if err != nil {
					return nil, err
				}
				es = append(es, v)
			}
			vals = append(vals, sliceValue(p.Type(), es))
			continue
		}
		v, err := lc.read(pkg, args[i], p.Type())
		if err != nil {
			return nil, err
		}
		vals = append(vals, v)
	}
	return vals, nil
}

// goRefuteHelper runs the call: RESULT 0 is its result, and RESULT 1 the
// message of a panic.
const goRefuteHelper = `func go2leanRefute(f func() string) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Printf("RESULT 1 %s\n", go2leanEsc(fmt.Sprint(r)))
		}
	}()
	s := f()
	fmt.Printf("RESULT 0 %s\n", go2leanEsc(s))
}

`

// leanHeader starts a Lean file that imports the model of the package.
func leanHeader(res *translate.Result) string {
	return fmt.Sprintf("import %s\nopen Go2Lean Std.WP\n\nnamespace %s\n", res.GenModule, res.Namespace)
}

// printable tells if the Lean side can print the results of fn.
func printable(fn translate.Func) bool {
	sig := fn.Obj.Type().(*types.Signature)
	for i := 0; i < sig.Results().Len(); i++ {
		rt := sig.Results().At(i).Type()
		if !supported(rt) && !isFloatType(rt) {
			return false
		}
	}
	return true
}

// leanEvalFile is the Lean program that prints, for the inputs: PRE and
// whether the requires lines hold; if they do, RESULT and the result, and
// POST and whether the ensures lines hold, or PANIC and the message of a
// panic. Go2Lean.placeholder prints the placeholders that it reaches.
func leanEvalFile(res *translate.Result, fn translate.Func, vals []value, scn *heapScenario) string {
	if scn != nil {
		return leanEvalFileHeap(res, fn, vals, scn)
	}
	var b strings.Builder
	b.WriteString(leanHeader(res))
	b.WriteString(leanStateShow)
	b.WriteString(leanShowInstances(res, []translate.Func{fn}))
	if len(res.Any) > 0 {
		b.WriteString(leanShowAny(res.Any))
	}
	b.WriteString(leanResult)
	b.WriteString("\ndef go2leanRefute : IO Unit := do\n")
	vars := make([]value, len(vals))
	for i, v := range vals {
		fmt.Fprintf(&b, "  let %s := %s\n", fn.Params[i], v.leanLit)
		vars[i] = value{leanLit: fn.Params[i]}
	}
	call := fn.Name
	for _, p := range fn.Params {
		call += " " + p
	}
	call = runIO(fn, call)
	// The model runs only if the requires lines hold: what it reaches
	// (a placeholder) is then the input's.
	fmt.Fprintf(&b, "  let go2leanPre := decide (%s)\n", fn.Pre)
	b.WriteString("  IO.println (\"PRE \" ++ toString go2leanPre)\n")
	b.WriteString("  if !go2leanPre then return\n")
	if printable(fn) {
		fmt.Fprintf(&b, "  IO.println (\"RESULT \" ++ %s)\n", leanCall(fn, vars))
	} else {
		fmt.Fprintf(&b, "  IO.println (\"RESULT \" ++ showResult (fun _ => \"(a value that go2lean cannot print)\") (%s))\n", call)
	}
	fmt.Fprintf(&b, "  match %s with\n", call)
	fmt.Fprintf(&b, "  | .ok go2leanR => IO.println (\"POST \" ++ toString (decide ((%s) go2leanR)))\n", fn.Post)
	b.WriteString("  | .error (.panic go2leanM) => IO.println (\"PANIC \" ++ go2leanM)\n")
	b.WriteString("  | .error (.exit go2leanC) => IO.println (\"EXIT \" ++ toString go2leanC)\n")
	fmt.Fprintf(&b, "\nend %s\n\ndef main : IO Unit := %s.go2leanRefute\n", res.Namespace, res.Namespace)
	return b.String()
}

// theoremFile is the Lean file with the theorem that the contract of fn is
// false for the inputs.
func theoremFile(res *translate.Result, fn translate.Func, vals []value, r *Refutation, tactic string, scn *heapScenario) string {
	var b strings.Builder
	fmt.Fprintf(&b, "/-\ngo2lean refute: the contract of %s is false for %s.\n", fn.Name, r.Call)
	fmt.Fprintf(&b, "Lean: %s\nGo:   %s\n", r.Lean, r.Go)
	if tactic == "native_decide" {
		b.WriteString("The proof uses native_decide: it trusts the Lean compiler (its axioms state what the compiled code computes).\n")
	}
	if r.Axioms != nil {
		fmt.Fprintf(&b, "Axioms: %s.\n", axiomList(r.Axioms))
	}
	b.WriteString("Check it with lake env lean <this file>, in the directory of go.mod.\n-/\n")
	b.WriteString(leanHeader(res))
	if scn != nil {
		// The inputs have a heap: the contract is false from it, the heap
		// that the run started from (issue #327). Both heaps of the
		// contract are the one at the call and the one after it
		// (HeapM.not_triple_state).
		b.WriteString("\n" + scn.leanMem(refuteMem, res.MemName))
		lemma := "HeapM.not_triple_state"
		if fn.MayPanic {
			lemma += "_mayPanic"
		}
		var lits []string
		for _, v := range vals {
			lits = append(lits, v.leanLit)
		}
		fmt.Fprintf(&b, "\ntheorem %s.refuted : ¬ %s.spec := fun h =>\n  %s (h %s) %s (by %s) (by %s)\n",
			fn.Name, fn.Name, lemma, strings.Join(lits, " "), refuteMem, tactic, tactic)
		fmt.Fprintf(&b, "\n#print axioms %s.refuted\n", fn.Name)
		fmt.Fprintf(&b, "\nend %s\n", res.Namespace)
		return b.String()
	}
	lemma := "GoM.not_triple"
	if fn.MayPanic {
		lemma = "GoM.not_triple_mayPanic"
	}
	world := ""
	switch {
	case fn.Heap:
		// A function that uses the heap: the contract is false from the
		// empty heap (issue #90). It holds for each heap at the call, and
		// its postcondition has the default frame after the part about the
		// result (HeapM.not_triple_at).
		lemma = strings.Replace(lemma, "GoM.not_triple", "HeapM.not_triple_at", 1)
		world = " {}"
	case fn.Input:
		// A function that reads an input: the contract is false from the
		// world at the start (issue #138).
		lemma = strings.Replace(lemma, "GoM.", "GoIO.", 1)
		world = " {}"
	}
	var lits []string
	for _, v := range vals {
		lits = append(lits, v.leanLit)
	}
	fmt.Fprintf(&b, "\ntheorem %s.refuted : ¬ %s.spec := fun h =>\n  %s (h %s) (by %s)%s (by %s)\n",
		fn.Name, fn.Name, lemma, strings.Join(lits, " "), tactic, world, tactic)
	fmt.Fprintf(&b, "\n#print axioms %s.refuted\n", fn.Name)
	fmt.Fprintf(&b, "\nend %s\n", res.Namespace)
	return b.String()
}

// refuteMem is the Lean name of the initial state of a refutation with a
// heap.
const refuteMem = "go2leanRefuteMem"

// leanEvalFileHeap is leanEvalFile for a function that runs from a heap: the
// state is the nodes of the pointer arguments (refuteMem), the requires lines
// are about it (h), and the ensures lines about the state after the call (h)
// and the one at the call (h0). The result is printed with the nodes that the
// pointers reach, as the Go side prints it.
func leanEvalFileHeap(res *translate.Result, fn translate.Func, vals []value, scn *heapScenario) string {
	var b strings.Builder
	b.WriteString(leanHeader(res))
	b.WriteString(leanStateShow)
	b.WriteString(leanShowInstances(res, []translate.Func{fn}))
	if len(res.Any) > 0 {
		b.WriteString(leanShowAny(res.Any))
	}
	b.WriteString(leanHeapHelpers(res))
	b.WriteString("\n" + scn.leanMem(refuteMem, res.MemName))
	b.WriteString("\ndef go2leanRefute : IO Unit := do\n")
	fmt.Fprintf(&b, "  let h0 : %s := %s\n  let h := h0\n", res.MemName, refuteMem)
	vars := make([]value, len(vals))
	for i, v := range vals {
		fmt.Fprintf(&b, "  let %s := %s\n", fn.Params[i], v.leanLit)
		vars[i] = value{leanLit: fn.Params[i], ptr: v.ptr, cell: v.cell}
	}
	fmt.Fprintf(&b, "  let go2leanPre := decide (%s)\n", fn.Pre)
	b.WriteString("  IO.println (\"PRE \" ++ toString go2leanPre)\n")
	b.WriteString("  if !go2leanPre then return\n")
	// The function can be in GoM (it only compares pointers): it runs in
	// HeapM by the lift.
	fmt.Fprintf(&b, "  match ((%s : HeapM %s _)).run h0 with\n", leanFnCall(fn, vars), res.MemName)
	b.WriteString("  | .ok (go2leanR, h) =>\n")
	b.WriteString(leanHeapText(fn, vars, "go2leanR", "    ", "h"))
	fmt.Fprintf(&b, "    IO.println (\"POST \" ++ toString (decide ((%s) go2leanR)))\n", fn.Post)
	b.WriteString("  | .error (.panic go2leanM) => IO.println (\"PANIC \" ++ go2leanM)\n")
	b.WriteString("  | .error (.exit go2leanC) => IO.println (\"EXIT \" ++ toString go2leanC)\n")
	fmt.Fprintf(&b, "\nend %s\n\ndef main : IO Unit := %s.go2leanRefute\n", res.Namespace, res.Namespace)
	return b.String()
}

// axiomList is the text of a list of axioms.
func axiomList(axs []string) string {
	if len(axs) == 0 {
		return "none"
	}
	return strings.Join(axs, ", ")
}

// runLeanFile runs Lean on src in the Lake project leanDir: with --run if
// run is true. It gives the output; an error is the error of Lean, with
// the output, unless run is false: then the output is the result.
func runLeanFile(leanDir, src string, run bool) (string, error) {
	tmpRoot := filepath.Join(leanDir, ".lake", "go2lean")
	if err := os.MkdirAll(tmpRoot, 0o755); err != nil {
		return "", err
	}
	tmp, err := os.MkdirTemp(tmpRoot, "refute")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(tmp)
	file := filepath.Join(tmp, "Refute.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return "", err
	}
	args := []string{"env", "lean", file}
	if run {
		args = []string{"env", "lean", "--run", file}
	}
	cmd := exec.Command("lake", args...)
	cmd.Dir = leanDir
	out, err := cmd.CombinedOutput()
	if err != nil && run {
		return "", fmt.Errorf("lean: %v\n%s", err, strings.ReplaceAll(string(out), file, "Refute.lean"))
	}
	return strings.ReplaceAll(string(out), file, "Refute.lean"), err
}

// Print writes the result.
func (r *Refutation) Print(w io.Writer) {
	fmt.Fprintf(w, "%s\n", r.Call)
	if !r.Requires && r.Placeholders == nil {
		fmt.Fprintf(w, "  The input does not meet the requires lines of %s: it is not a counterexample.\n", r.Func)
		return
	}
	if r.Placeholders != nil {
		fmt.Fprintf(w, "  Lean: %s (model only: the compiled model reaches %s)\n", r.Lean, strings.Join(r.Placeholders, ", "))
	} else {
		fmt.Fprintf(w, "  Lean: %s\n", r.Lean)
	}
	fmt.Fprintf(w, "  Go:   %s\n", r.Go)
	if r.Placeholders == nil && r.Lean != r.Go && !same(r.Go, r.Lean) && !(r.LeanPanic && r.GoPanic) {
		fmt.Fprintf(w, "  The model and Go give different results: run go2lean run-diff on the package.\n")
	}
	switch {
	case r.Holds && r.LeanPanic:
		fmt.Fprintf(w, "  The model panics, and the contract permits it (//lean:may_panic): the input is not a counterexample.\n")
	case r.Holds:
		fmt.Fprintf(w, "  The contract of %s holds for this input: it is not a counterexample.\n", r.Func)
	case r.Proved:
		how := "decide"
		if r.Tactic == "native_decide" {
			how = "native_decide (it trusts the Lean compiler)"
		}
		fmt.Fprintf(w, "  The contract of %s is false for this input: Lean proved %s.refuted : ¬ %s.spec, by %s.\n", r.Func, r.Func, r.Func, how)
		fmt.Fprintf(w, "  Axioms of the proof: %s.\n", axiomList(r.Axioms))
	case r.Undecided:
		fmt.Fprintf(w, "  Cannot decide: the model reaches %s, whose value the model does not know (an opaque value, a trusted function, or a stand-in such as the order of a map). The compiled model gives a stand-in there and not what Go gives, so go2lean refute does not decide the contract with it, and the kernel (decide) could not prove the theorem without it.\n", strings.Join(r.Placeholders, ", "))
	default:
		fmt.Fprintf(w, "  The model shows that the contract of %s is false for this input, but Lean did not prove it:\n%s", r.Func, indent(r.ProofError))
	}
}

func indent(s string) string {
	var b strings.Builder
	for _, l := range strings.Split(strings.TrimRight(s, "\n"), "\n") {
		b.WriteString("    " + l + "\n")
	}
	return b.String()
}
