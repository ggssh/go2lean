package main

import (
	"bytes"
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"time"

	"github.com/kitproj/go2lean/internal/translate"
)

// Guardrail version 2 (issue #300): a change to the requires and ensures
// lines of a locked function passes when the new contract is at least as
// strong as the one in contracts.lock, and fails otherwise.
//
// The new contract is at least as strong when
//
//  1. old.requires → new.requires, and
//  2. old.requires ∧ new.ensures → old.ensures,
//
// for all parameters and results. By the rule of consequence, code that
// meets the new contract then meets the old one. The two implications are
// about the parameters and the result, not the body. check translates the
// old lines (from the lock) in the package as it is now, states the two
// implications in Lean, and has Lean prove them (lockProof). If Lean does not
// prove one, or if the change is not one that this check can compare, the
// contract counts as weaker and fails: the check can reject a stronger
// contract by mistake, and never accepts a weaker one.

// A lockCmp is a change of a contract to compare by strength.
type lockCmp struct {
	old, cur *lockEntry
}

func comparedKind(line string) bool {
	return strings.HasPrefix(line, "requires ") || strings.HasPrefix(line, "ensures ")
}

// kindLines gives the text of the lines of a kind.
func kindLines(lines []string, kind string) []string {
	var out []string
	for _, l := range lines {
		if rest, ok := strings.CutPrefix(l, kind+" "); ok {
			out = append(out, rest)
		}
	}
	return out
}

func equalMultiset(a, b []string) bool {
	x, y := multisetDiff(a, b)
	return len(x) == 0 && len(y) == 0
}

// subMultiset tells if each line of a is in b (as many times as in a).
func subMultiset(a, b []string) bool {
	x, _ := multisetDiff(a, b)
	return len(x) == 0
}

// lineDiff describes the lines that are gone and new.
func lineDiff(old, cur []string) string {
	gone, added := multisetDiff(old, cur)
	var parts []string
	for _, l := range gone {
		parts = append(parts, "- //lean:"+l)
	}
	for _, l := range added {
		parts = append(parts, "+ //lean:"+l)
	}
	return strings.Join(parts, "; ")
}

// contractKeywords are the words of a contract that are not names of the
// package: the syntax of contracts, and the predeclared names that they use.
var contractKeywords = map[string]bool{
	"forall": true, "exists": true, "old": true, "len": true, "perm": true,
	"nil": true, "true": true, "false": true, "result": true,
	"int": true, "int8": true, "int16": true, "int32": true, "int64": true,
	"uint": true, "uint8": true, "uint16": true, "uint32": true, "uint64": true,
	"byte": true, "rune": true, "bool": true, "string": true, "has": true,
}

var resultNRE = regexp.MustCompile(`^result[0-9]+$`)

// foreignName finds a name in the text of a contract that the comparison
// cannot trust to mean the same as when the contract was locked: any name
// that is not a parameter, a result, a variable of a quantifier or a word of
// the syntax of contracts. A package constant, a type, a //lean:def function
// or an imported package can change its meaning while the text stays the
// same, and then the check would compare two contracts of different
// meanings. A name after a dot is a field or a method, and the type of its
// value is checked by plainType.
func foreignName(text string, locals map[string]bool, pkgScope *types.Scope) string {
	var sc scanner.Scanner
	fset := token.NewFileSet()
	src := []byte(text)
	sc.Init(fset.AddFile("", fset.Base(), len(src)), src, nil, 0)
	bound := map[string]bool{}
	binding := false
	prev := token.ILLEGAL
	for {
		_, tok, lit := sc.Scan()
		if tok == token.EOF {
			return ""
		}
		switch {
		case tok == token.IDENT && (lit == "forall" || lit == "exists"):
			binding = true
		case tok == token.COLON && binding:
			if prev == token.COLON {
				binding = false
			}
		case tok == token.IDENT && prev != token.PERIOD:
			switch {
			case binding:
				// A bound variable or its type. A name of the package
				// would be the same name outside the quantifier.
				if !contractKeywords[lit] {
					if pkgScope != nil && pkgScope.Lookup(lit) != nil {
						return lit
					}
					bound[lit] = true
				}
			case contractKeywords[lit] || locals[lit] || bound[lit] || resultNRE.MatchString(lit):
			default:
				return lit
			}
		}
		prev = tok
	}
}

// plainType tells if the type is built from basic types, slices, arrays and
// maps only: a type whose meaning cannot change while its name stays the
// same.
func plainType(t types.Type) bool {
	switch t := t.(type) {
	case *types.Basic:
		return t.Info()&types.IsUntyped == 0
	case *types.Slice:
		return plainType(t.Elem())
	case *types.Array:
		return plainType(t.Elem())
	case *types.Map:
		return plainType(t.Key()) && plainType(t.Elem())
	}
	return false
}

// rewriteContract replaces the requires and ensures lines in the doc comment
// of a function by the lines of the lock, and keeps the other lines. It gives
// nil if it does not find the function.
func rewriteContract(path string, src []byte, name string, lines []string) []byte {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, path, src, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		return nil
	}
	for _, d := range f.Decls {
		fd, ok := d.(*ast.FuncDecl)
		if !ok || fd.Doc == nil || funcName(fd) != name {
			continue
		}
		var keep, ours []string
		first := true
		for _, c := range fd.Doc.List {
			rest, ok := strings.CutPrefix(c.Text, "//lean:")
			if ok {
				fields := strings.Fields(rest)
				if len(fields) > 0 && (fields[0] == "requires" || fields[0] == "ensures") {
					if first {
						keep = append(keep, "")
						first = false
					}
					continue
				}
			}
			keep = append(keep, c.Text)
		}
		if first {
			return nil
		}
		for _, l := range lines {
			ours = append(ours, "//lean:"+l)
		}
		var text []string
		for _, k := range keep {
			if k == "" {
				text = append(text, ours...)
			} else {
				text = append(text, k)
			}
		}
		start := fset.Position(fd.Doc.Pos()).Offset
		end := fset.Position(fd.Doc.End()).Offset
		var out bytes.Buffer
		out.Write(src[:start])
		out.WriteString(strings.Join(text, "\n"))
		out.Write(src[end:])
		return out.Bytes()
	}
	return nil
}

// lockStatement is one implication, as a Lean theorem about a function.
type lockStatement struct {
	name       string // F.lock_requires or F.lock_ensures: the name of a proof by hand
	stmt, text string // the statement, and the theorem with the tactics
}

// lockProof is the Lean source that checks the implications of the new
// contract of one function. It gives "" and a reason if the function is not
// one that the check compares.
//
// For hand-written proofs: a theorem F.lock_requires or F.lock_ensures in the
// proof file of the package, with the statement that this file gives, is used.
func lockProof(cmp *lockCmp, curRes, oldRes *translate.Result, hasProofs bool) (stmts []lockStatement, src, reason string) {
	find := func(res *translate.Result) *translate.Func {
		for i := range res.Funcs {
			f := &res.Funcs[i]
			if f.Obj != nil && f.Obj.Name() == cmp.cur.name && f.Obj.Type().(*types.Signature).Recv() == nil {
				return f
			}
		}
		return nil
	}
	cf, of := find(curRes), find(oldRes)
	if cf == nil || of == nil {
		return nil, "", "the function is not in the model"
	}
	switch {
	case cf.Trusted || of.Trusted:
		return nil, "", "the function is //lean:trusted"
	case cf.Heap || of.Heap || cf.HeapContract || of.HeapContract:
		return nil, "", "the function uses the heap (pointers); its contracts cannot be compared yet"
	case cf.Input || of.Input:
		return nil, "", "the function reads an input; its contracts cannot be compared yet"
	case len(cf.Defs) > 0 || len(of.Defs) > 0:
		return nil, "", "a contract calls a //lean:def function, which can change"
	case len(cf.InOut) > 0:
		return nil, "", "the function writes a slice parameter; its contracts cannot be compared yet"
	case cf.Binders != of.Binders || cf.ResultType != of.ResultType:
		return nil, "", "the parameters or the result differ"
	case of.MayPanic && !cf.MayPanic:
		// Stronger: the old contract allowed a panic, the new one does not.
	case cf.MayPanic && !of.MayPanic:
		return nil, "", "it is now //lean:may_panic"
	}
	sig := cf.Obj.Type().(*types.Signature)
	if sig.TypeParams().Len() > 0 {
		return nil, "", "the function is generic"
	}
	locals := map[string]bool{}
	for _, tup := range []*types.Tuple{sig.Params(), sig.Results()} {
		for i := 0; i < tup.Len(); i++ {
			v := tup.At(i)
			if !plainType(v.Type()) {
				return nil, "", fmt.Sprintf("the type %s of %s is not a basic type, a slice, an array or a map, so its meaning can change", v.Type(), orBlank(v.Name()))
			}
			locals[v.Name()] = true
		}
	}
	for _, e := range []*lockEntry{cmp.old, cmp.cur} {
		for _, l := range e.lines {
			if !comparedKind(l) {
				continue
			}
			_, text, _ := strings.Cut(l, " ")
			if n := foreignName(text, locals, curRes.Package.Scope()); n != "" {
				return nil, "", fmt.Sprintf("the line //lean:%s names %s, which is not a parameter or a result, so its meaning can change", l, n)
			}
		}
	}
	// A name for the result that no text uses.
	res := "res_"
	for strings.Contains(cf.Binders+cf.Pre+cf.Post+of.Pre+of.Post, res) {
		res += "_"
	}
	fn := cf.Name
	tactic := func(proof string) string {
		return " := by\n  first\n    | exact " + proof + "\n    | (intros; omega)\n    | (intros; simp_all; done)\n    | (intros; grind)\n"
	}
	binders := strings.TrimSpace(cf.Binders)
	if binders != "" {
		binders += " "
	}
	reqStmt := fmt.Sprintf("∀ %s,\n    (%s) → (%s)", strings.TrimSpace(binders), of.Pre, cf.Pre)
	ensStmt := fmt.Sprintf("∀ %s(%s : %s),\n    (%s) → (%s) %s → (%s) %s", binders, res, cf.ResultType, of.Pre, cf.Post, res, of.Post, res)
	stmts = []lockStatement{
		{fn + ".lock_requires", reqStmt, "theorem " + fn + ".lock_requires_check : " + reqStmt + tactic(fn+".lock_requires")},
		{fn + ".lock_ensures", ensStmt, "theorem " + fn + ".lock_ensures_check : " + ensStmt + tactic(fn+".lock_ensures")},
	}
	_ = hasProofs
	return stmts, "", ""
}

func orBlank(s string) string {
	if s == "" {
		return "a result"
	}
	return s
}

// lockFileFor assembles the Lean file that checks the statements of the
// functions of one package, and prints the status of each.
func lockFileFor(res *translate.Result, hasProofs bool, stmts []lockStatement) string {
	var b strings.Builder
	fmt.Fprintf(&b, "import %s\n", res.GenModule)
	if hasProofs {
		fmt.Fprintf(&b, "import %s\n", res.ProofModule)
	}
	b.WriteString("open Go2Lean Std.WP\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false\n")
	fmt.Fprintf(&b, "namespace %s\n", res.Namespace)
	for _, s := range stmts {
		b.WriteString("\n" + s.text)
	}
	fmt.Fprintf(&b, "\nend %s\n", res.Namespace)
	b.WriteString("\nopen Lean Elab Command in\nrun_cmd do\n  let kenv := (← getEnv).checked.get\n  for (i, t) in ([\n")
	for i, s := range stmts {
		sep := ","
		if i == len(stmts)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "      (%d, `%s.%s_check)%s\n", i, res.Namespace, s.name, sep)
	}
	b.WriteString(`    ] : List (Nat × Name)) do
    let s ← if (kenv.find? t).isNone then pure "failed"
      else do
        let axs ← liftCoreM (collectAxioms t)
        let std : List Name := [` + "``propext, ``Classical.choice, ``Quot.sound" + `]
        pure (if axs.all (fun a => std.contains a) then "proved" else "failed")
    IO.println s!"GO2LEAN_LOCK {i} {s}"
`)
	return b.String()
}

var lockResultRE = regexp.MustCompile(`GO2LEAN_LOCK (\d+) (\w+)`)

// leanBuildFailure keeps the part of the output of Lean that says why a
// theorem failed.
func leanBuildFailure(out []byte) string {
	var keep []string
	for _, l := range strings.Split(string(out), "\n") {
		if strings.Contains(l, "error") || strings.HasPrefix(l, "  ") {
			keep = append(keep, l)
		}
	}
	if len(keep) > 12 {
		keep = keep[:12]
	}
	return strings.Join(keep, "\n")
}

// checkStronger decides the changes that lockProblems left to compare. It
// runs after the model is built. It returns the number of changes that fail.
func checkStronger(pending []*lockCmp, stdout, stderr io.Writer) (int, error) {
	byPkg := map[*goPackage][]*lockCmp{}
	var order []*goPackage
	for _, c := range pending {
		p := c.cur.goPkg
		if _, ok := byPkg[p]; !ok {
			order = append(order, p)
		}
		byPkg[p] = append(byPkg[p], c)
	}
	failed := 0
	for _, pkg := range order {
		cmps := byPkg[pkg]
		srcs, opts, err := translate.Load(pkg.Dir, translate.Options{PkgPath: pkg.ImportPath, ModulePath: pkg.Module.Path, Version: buildVersion()})
		if err != nil {
			return failed, err
		}
		curRes, err := translate.Sources(srcs, opts)
		if err != nil {
			return failed, err
		}
		_, statErr := os.Stat(filepath.Join(pkg.Dir, translate.ProofFileName(pkg.Name)))
		hasProofs := statErr == nil
		var stmts []lockStatement
		var owners []*lockCmp // the change of each statement
		for _, c := range cmps {
			fail := func(why string) {
				failed++
				fmt.Fprintf(stderr, "%s: %s differs from the lock, and is not shown to be at least as strong: %s\n", c.cur.pos, c.cur.display(), why)
			}
			// The old lines, in the code of the package as it is now.
			var path string
			var changed []byte
			for p, src := range srcs {
				if out := rewriteContract(p, src, c.cur.name, linesOf(c.old)); out != nil {
					path, changed = p, out
					break
				}
			}
			if changed == nil {
				fail("the old contract could not be put back in the source")
				continue
			}
			mut := map[string][]byte{}
			for k, v := range srcs {
				mut[k] = v
			}
			mut[path] = changed
			oldRes, err := translate.Sources(mut, opts)
			if err != nil {
				fail("the old contract does not translate in the code as it is now (" + firstLine(err.Error()) + ")")
				continue
			}
			ss, _, why := lockProof(c, curRes, oldRes, hasProofs)
			if why != "" {
				fail(why + ". The change is weaker or different until a person runs go2lean lock")
				continue
			}
			for range ss {
				owners = append(owners, c)
			}
			stmts = append(stmts, ss...)
		}
		if len(stmts) == 0 {
			continue
		}
		dir := pkg.Module.Dir
		got, out, err := runLockProof(dir, lockFileFor(curRes, hasProofs, stmts), len(stmts))
		if err != nil {
			return failed, err
		}
		bad := map[*lockCmp]bool{}
		for i, s := range stmts {
			if got[i] != "proved" {
				if !bad[owners[i]] {
					bad[owners[i]] = true
					failed++
				}
				which := "its precondition is not implied by the old one"
				if strings.HasSuffix(s.name, "lock_ensures") {
					which = "the new postcondition does not imply the old one"
				}
				fmt.Fprintf(stderr, "%s: %s differs from the lock, and is not shown to be at least as strong: %s.\n"+
					"  A person who accepts the change runs go2lean lock. To prove it by hand, put this in %s, in the namespace %s:\n    theorem %s : %s\n",
					owners[i].cur.pos, owners[i].cur.display(), which,
					displayPath(filepath.Join(pkg.Dir, translate.ProofFileName(pkg.Name))), curRes.Namespace, s.name, s.stmt)
			}
		}
		_ = out
		for _, c := range cmps {
			if !bad[c] && contains(owners, c) {
				fmt.Fprintf(stdout, "note: %s differs from the lock, and Lean proved that it is at least as strong; go2lean lock records it\n", c.cur.display())
			}
		}
	}
	return failed, nil
}

func contains(cs []*lockCmp, c *lockCmp) bool {
	for _, x := range cs {
		if x == c {
			return true
		}
	}
	return false
}

func linesOf(e *lockEntry) []string {
	var out []string
	for _, l := range e.lines {
		if comparedKind(l) {
			out = append(out, l)
		}
	}
	return out
}

// runLockProof runs Lean on the file in the Lake project in dir, and gives
// the status of each statement.
func runLockProof(dir, src string, n int) (map[int]string, string, error) {
	lean, err := newLeanRunner(dir)
	if err != nil {
		return nil, "", err
	}
	defer lean.close()
	file := filepath.Join(lean.tmp, "LockCheck.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return nil, "", err
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	cmd := lean.command(ctx, file)
	out, _ := cmd.CombinedOutput()
	got := map[int]string{}
	for _, m := range lockResultRE.FindAllSubmatch(out, -1) {
		var i int
		fmt.Sscan(string(m[1]), &i)
		got[i] = string(m[2])
	}
	if len(got) != n {
		return nil, "", fmt.Errorf("lean could not check the contracts against %s:\n%s", lockFile, tail(string(out), 20))
	}
	return got, leanBuildFailure(out), nil
}

// command makes the command that runs Lean on a file.
func (l *leanRunner) command(ctx context.Context, file string) *exec.Cmd {
	cmd := exec.CommandContext(ctx, l.lean, file)
	cmd.Dir = l.dir
	cmd.Env = l.env
	cmd.WaitDelay = 5 * time.Second
	return cmd
}
