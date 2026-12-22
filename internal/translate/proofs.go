package translate

import (
	"fmt"
	"go/types"
	"strconv"
	"strings"
)

// ProofStub gives the default proof of the contract of one function.
func ProofStub(fn Func) string {
	var b strings.Builder
	fmt.Fprintf(&b, "theorem %s.correct : %s.spec := by\n", fn.Name, fn.Name)
	if len(fn.Params) > 0 {
		fmt.Fprintf(&b, "  intro %s\n", strings.Join(fn.Params, " "))
	}
	b.WriteString(funcParamHyps(fn))
	if fn.Heap {
		// The contract holds for each heap h0 at the call (issue #90). The
		// proof unfolds the //lean:def functions that the contract calls.
		b.WriteString("  intro h0\n")
		fmt.Fprintf(&b, "  go_verify_heap [%s]\n", strings.Join(append([]string{fn.Name}, fn.Defs...), ", "))
		fmt.Fprintf(&b, "go_spec %s.correct\n", fn.Name)
		return b.String()
	}
	fmt.Fprintf(&b, "  go_verify [%s]\n", fn.Name)
	fmt.Fprintf(&b, "go_spec %s.correct\n", fn.Name)
	return b.String()
}

// funcParamHyps gives, for each parameter of a function that is a function
// value, the hypothesis that vcgen uses for a call of it: a call returns the
// value that the contract reads as f(x) (GoM.triple_returns). The proof of
// the contract of the function must show, for each call, that it returns:
// that is what `//lean:requires returns(f(x))` says.
func funcParamHyps(fn Func) string {
	if fn.Obj == nil {
		return ""
	}
	sig := fn.Obj.Type().(*types.Signature)
	ps := allParams(sig)
	if len(fn.Params) < len(ps) {
		return ""
	}
	names := fn.Params[len(fn.Params)-len(ps):]
	var b strings.Builder
	for i, p := range ps {
		funcHyps(&b, p.Type(), names[i], strings.Trim(names[i], "«»"), 3)
	}
	return b.String()
}

// funcHyps writes the hypothesis of funcParamHyps for the value term of
// type ty, named name in the hypothesis: for a function, and for each field
// of a function type of a struct (issue #91), to depth levels of fields.
func funcHyps(b *strings.Builder, ty types.Type, term, name string, depth int) {
	switch u := ty.Underlying().(type) {
	case *types.Signature:
		n := u.Params().Len()
		var args []string
		for k := 0; k < n; k++ {
			args = append(args, fmt.Sprintf("a%d", k))
		}
		call := "GoFunc.call" + strconv.Itoa(n) + " " + term
		if n > 4 {
			call = "GoFunc.get " + term
		}
		binder := "fun " + strings.Join(args, " ") + " => "
		if n == 0 {
			binder = ""
		}
		fmt.Fprintf(b, "  have %s := %sGoM.triple_returns (%s%s)\n",
			leanName("h_"+name), binder, call, strings.Join(append([]string{""}, args...), " "))
	case *types.Struct:
		if depth == 0 {
			return
		}
		for i := 0; i < u.NumFields(); i++ {
			f := u.Field(i)
			if f.Embedded() || !holdsFunc(f.Type()) {
				continue
			}
			funcHyps(b, f.Type(), term+"."+leanField(f.Name()), name+"_"+f.Name(), depth-1)
		}
	}
}

// SystemProofStub gives the proof that a concurrent program does not
// deadlock or panic. Compiled code computes a certificate (all reachable
// states and their successors), and the Lean kernel checks it (see
// lean/Go2Lean/Conc.lean).
func SystemProofStub(name string) string {
	return fmt.Sprintf("set_option maxRecDepth 100000 in\n"+
		"/-- No reachable state of the program that %s starts is deadlocked or panicked or has a data race. -/\n"+
		"theorem %s.safe : Conc.Safe %s.system :=\n  Conc.cert_safe _ (conc_cert%% %s.system) false (by decide +kernel)\n", name, name, name, name)
}

// TerminationProofStub gives the proof that every execution of a concurrent
// program ends with each goroutine at its end, and its corollary for locks:
// a goroutine that waits at a Lock gets it (leads_to).
func TerminationProofStub(name string) string {
	return fmt.Sprintf("set_option maxRecDepth 100000 in\n"+
		"/-- Every execution of the program that %s starts, in every schedule, ends with each\n"+
		"goroutine at its end. -/\n"+
		"theorem %s.terminates : Conc.Terminates %s.system :=\n  Conc.cert_terminates _ (conc_cert%% %s.system) (by decide +kernel)\n\n"+
		"/-- A goroutine that waits at a Lock gets the lock: it does not wait there forever. -/\n"+
		"theorem %s.locksGranted (i : Nat) :\n"+
		"    Conc.LeadsTo %s.system (fun s => Conc.waitingLock %s.system s i)\n"+
		"      (fun s => ¬ Conc.waitingLock %s.system s i) :=\n"+
		"  Conc.lock_leadsTo _ %s.terminates i\n", name, name, name, name, name, name, name, name, name)
}

// AlwaysProofStub gives the proof that a //lean:always condition holds in
// each reachable state of a concurrent program. The kernel checks the
// certificate of the program, and the condition in each of its states.
func AlwaysProofStub(a Always) string {
	return fmt.Sprintf("set_option maxRecDepth 100000 in\n"+
		"/-- In each reachable state of the program that %s starts: `%s`. -/\n"+
		"theorem %s.always_%d : Conc.Always %s.system (fun s => Conc.holds %s.invariant_%d s = true) :=\n"+
		"  Conc.cert_always _ (conc_cert%% %s.system) false _ (by decide +kernel) (by decide +kernel)\n",
		a.System, docText(a.Text), a.System, a.N, a.System, a.System, a.N, a.System)
}

// ProofFile gives the content of the proof file of a package. existing is
// the current content, or "" if there is no file. ProofFile adds a stub for
// each function that has no theorem F.correct, before the end of the
// namespace, and an import of the proofs of each package that the code calls
// now. It does not change other text: the proofs belong to the person who
// writes them.
func ProofFile(res *Result, existing string) string {
	var missing []string
	for _, sys := range res.Systems {
		if !strings.Contains(existing, "theorem "+sys+".safe ") {
			missing = append(missing, SystemProofStub(sys))
		}
	}
	for _, sys := range res.Terminating {
		if !strings.Contains(existing, "theorem "+sys+".terminates ") {
			missing = append(missing, TerminationProofStub(sys))
		}
	}
	for _, a := range res.Always {
		if !strings.Contains(existing, fmt.Sprintf("theorem %s.always_%d ", a.System, a.N)) {
			missing = append(missing, AlwaysProofStub(a))
		}
	}
	for _, fn := range res.Funcs {
		if fn.Trusted {
			continue // the generated file has the axiom
		}
		if strings.Contains(existing, "theorem "+fn.Name+".correct ") {
			continue
		}
		if len(fn.Cycle) > 0 {
			// The proofs of the functions that call each other are one.
			if stub := cycleStub(res, fn, existing); stub != "" {
				missing = append(missing, stub)
			}
			continue
		}
		missing = append(missing, ProofStub(fn))
	}
	if existing == "" {
		var b strings.Builder
		fmt.Fprintf(&b, "/-\nProofs of the contracts of package %s.\n\n", res.Package.Name())
		b.WriteString("go2lean made this file. `go2lean gen` adds a proof for each new\nfunction; it does not change the proofs that are here.\n-/\n")
		fmt.Fprintf(&b, "import %s\n", res.GenModule)
		// The proofs of the other packages register their contracts.
		for _, d := range res.Deps {
			fmt.Fprintf(&b, "import %s\n", d.ProofModule)
		}
		fmt.Fprintf(&b, "\nopen Go2Lean Std.WP\n\nnamespace %s\n", res.Namespace)
		for _, m := range missing {
			b.WriteString("\n" + m)
		}
		fmt.Fprintf(&b, "\nend %s\n", res.Namespace)
		return b.String()
	}
	// An import of the proofs of a package that the code calls now.
	for _, d := range res.Deps {
		imp := "import " + d.ProofModule + "\n"
		if !strings.Contains(existing, imp) {
			genImp := "import " + res.GenModule + "\n"
			existing = strings.Replace(existing, genImp, genImp+imp, 1)
		}
	}
	if len(missing) == 0 {
		return existing
	}
	add := "\n" + strings.Join(missing, "\n")
	end := "end " + res.Namespace
	if i := strings.LastIndex(existing, end); i >= 0 {
		return existing[:i] + strings.TrimPrefix(add, "\n") + "\n" + existing[i:]
	}
	return existing + add
}
