package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/kitproj/go2lean/internal/diff"
	"github.com/kitproj/go2lean/internal/mutate"
	"github.com/kitproj/go2lean/internal/translate"
)

// go2lean mutate (issue #186) measures the strength of the contracts. For
// each function with a proved contract, it makes mutants of the Go code
// (internal/mutate), translates each one, and runs the proofs of the package
// on the model of the mutant. A mutant whose function still meets its
// contract survived: the contract does not tell the mutant from the function.
//
// Nothing in the package directory changes: a mutant is translated from
// memory, and Lean checks it in a file in a temporary directory, which has
// the model of the mutant and then the proof file of the package.

// The status of a mutant.
const (
	// The proof of the contract fails on the model of the mutant (or the
	// model does not build, or the proof runs out of time).
	mutKilled = "killed"
	// The proof passes, and Go gives another result for the mutant than
	// for the function on some input: the contract is weak.
	mutSurvived = "survived"
	// The proof passes, and Go gives the same results for the mutant and
	// the function on all the inputs of run-diff: the mutant probably does
	// what the function does, and says nothing about the contract.
	mutEquivalent = "equivalent"
	// The proof passes, and run-diff cannot make inputs for the function,
	// so nothing tells if the mutant does what the function does.
	mutUnknown = "survived-untested"
	// The model of the mutant is the model of the function, and Go gives
	// another result for the two: the translator lost the change. That is
	// an unsound translation.
	mutLost = "lost"
)

// mutateOptions are the flags of go2lean mutate.
type mutateOptions struct {
	max     int            // mutants for each function; 0 is all
	run     *regexp.Regexp // only the functions that match
	timeout time.Duration  // for the proofs of one mutant; 0 is from the time of the proofs
	jobs    int            // mutants at one time
	cases   int            // inputs to compare a survivor with the function in Go
	verbose bool
	json    bool
}

// mutantReport is the result of one mutant, as -json prints it.
type mutantReport struct {
	Package  string `json:"package"`
	Func     string `json:"func"`
	Contract string `json:"contract"` // file:line of the contract
	Pos      string `json:"pos"`      // file:line:column of the change
	Kind     string `json:"kind"`
	Change   string `json:"change"`
	Status   string `json:"status"`
	// Note says why: "the proof ran out of time", "the model does not build".
	Note string `json:"note,omitempty"`
}

// mutatePackage is the result for one package.
type mutatePackage struct {
	dir     string
	funcs   int
	reports []mutantReport
	// unproved are the functions with no proved contract, which have no mutants.
	unproved []string
	// weak are the functions with //lean:weak, "F: reason": no mutants.
	weak []string
	// invalid counts the mutants that do not compile or that the translator
	// does not support, and same the mutants with the model of the function
	// that Go does not tell from it.
	invalid, same int
}

// mutateCmd runs go2lean mutate on the package directories. The exit code
// is 1 if a mutant survived.
func mutateCmd(dirs []string, o mutateOptions, stdout, stderr io.Writer) (int, error) {
	pkgs, err := goPackages(dirs)
	if err != nil {
		return 1, err
	}
	code := 0
	var all []mutantReport
	for _, pkg := range pkgs {
		r, err := mutatePkg(pkg, o, stderr)
		if err != nil {
			fmt.Fprintf(stderr, "%s: %v\n", displayPath(pkg.Dir), err)
			code = 1
			continue
		}
		for _, m := range r.reports {
			if m.Status == mutSurvived || m.Status == mutUnknown || m.Status == mutLost {
				code = 1
			}
		}
		all = append(all, r.reports...)
		if !o.json {
			r.print(stdout, o.verbose)
		}
	}
	if o.json {
		if all == nil {
			all = []mutantReport{}
		}
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(all); err != nil {
			return 1, err
		}
	}
	return code, nil
}

// mutTarget is a function to mutate.
type mutTarget struct {
	fn       translate.Func
	key      string
	contract token.Position
	mutants  []mutate.Mutant
}

// mutJob is one mutant to check.
type mutJob struct {
	t   *mutTarget
	m   mutate.Mutant
	gen string // the model of the mutant; "" if it is the model of the function
	rep mutantReport
}

func mutatePkg(pkg *goPackage, o mutateOptions, stderr io.Writer) (*mutatePackage, error) {
	p, err := openProject(pkg.Module.Dir, pkg.Module.Path)
	if err != nil {
		return nil, err
	}
	// The model and the proofs as they are now. The build makes the Lean
	// modules that the file of a mutant imports.
	if err := p.genTarget(pkg, io.Discard); err != nil {
		return nil, err
	}
	if err := p.saveRoots(); err != nil {
		return nil, err
	}
	names := pkg.names()
	build := exec.Command("lake", "build", names.ProofModule)
	build.Dir = p.dir
	if out, err := build.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("lake build %s: %v\n%s\nthe proofs must pass before go2lean mutate: run go2lean check", names.ProofModule, err, out)
	}
	proofs, err := os.ReadFile(filepath.Join(pkg.Dir, translate.ProofFileName(pkg.Name)))
	if err != nil {
		return nil, err
	}
	srcs, opts, err := translate.Load(pkg.Dir, translate.Options{PkgPath: pkg.ImportPath, ModulePath: pkg.Module.Path, Version: buildVersion()})
	if err != nil {
		return nil, err
	}
	res, err := translate.Sources(srcs, opts)
	if err != nil {
		return nil, err
	}
	lean, err := newLeanRunner(p.dir)
	if err != nil {
		return nil, err
	}
	defer lean.close()

	// The functions, with the place of each in the source.
	fset := token.NewFileSet()
	decls := map[string]*ast.FuncDecl{}
	declFile := map[string]string{}
	for path, src := range srcs {
		f, err := parser.ParseFile(fset, path, src, parser.ParseComments)
		if err != nil {
			return nil, err
		}
		for _, d := range f.Decls {
			if fd, ok := d.(*ast.FuncDecl); ok {
				decls[declKey(fd)] = fd
				declFile[declKey(fd)] = path
			}
		}
	}
	out := &mutatePackage{dir: pkg.Dir}
	var targets []*mutTarget
	for _, fn := range res.Funcs {
		if fn.Trusted || fn.Obj == nil || (o.run != nil && !o.run.MatchString(fn.Name)) {
			continue
		}
		key := objKey(fn.Obj)
		fd := decls[key]
		if fd == nil || fd.Body == nil {
			continue
		}
		if reason, ok := weakReason(fd); ok {
			out.weak = append(out.weak, fn.Name+": "+reason)
			continue
		}
		targets = append(targets, &mutTarget{fn: fn, key: key, contract: contractPos(fset, fd)})
	}
	if len(targets) == 0 {
		return out, nil
	}

	// The proofs of the model as it is: the functions with a proved
	// contract, and the time of the proofs.
	start := time.Now()
	base, err := lean.check(context.Background(), mutantLean(res.Gen, string(proofs), names.GenModule, res.Namespace, targets))
	if err != nil {
		return nil, err
	}
	timeout := o.timeout
	if timeout == 0 {
		timeout = 3*time.Since(start) + 30*time.Second
	}
	var proved []*mutTarget
	for i, t := range targets {
		if base[i] == "proved" {
			proved = append(proved, t)
		} else {
			out.unproved = append(out.unproved, t.fn.Name)
		}
	}
	out.funcs = len(proved)

	// The mutants: the ones that compile and that the translator supports.
	// The translations run one after the other (see translate.Load).
	var jobs []*mutJob
	for _, t := range proved {
		path := declFile[t.key]
		n, first := 0, len(jobs)
		for _, m := range mutate.Spread(mutate.Func(fset, srcs[path], decls[t.key])) {
			if o.max > 0 && n >= o.max {
				break
			}
			mut := map[string][]byte{}
			for k, v := range srcs {
				mut[k] = v
			}
			mut[path] = m.Src
			mres, err := translate.Sources(mut, opts)
			if err != nil || !hasFunc(mres, t.key) {
				out.invalid++
				continue
			}
			n++
			j := &mutJob{t: t, m: m, rep: mutantReport{
				Package: displayPath(pkg.Dir), Func: t.fn.Name,
				Contract: posString(t.contract, false), Pos: posString(m.Pos, true),
				Kind: m.Kind, Change: m.Desc,
			}}
			if mres.Gen != res.Gen {
				j.gen = mutantLean(mres.Gen, string(proofs), names.GenModule, res.Namespace, []*mutTarget{t})
			}
			jobs = append(jobs, j)
		}
		// In the order of the source.
		own := jobs[first:]
		sort.SliceStable(own, func(a, b int) bool {
			return own[a].m.Pos.Offset < own[b].m.Pos.Offset
		})
	}

	// Go on the function, for each function once.
	goOpts := diff.Options{Cases: o.cases, Seed: 1}
	type goBase struct {
		once sync.Once
		out  []string
		err  error
	}
	bases := map[string]*goBase{}
	for _, t := range proved {
		bases[t.key] = &goBase{}
	}
	// sameInGo tells if Go gives the same results for the mutant and for
	// the function; ok is false if the test has no inputs for the function.
	sameInGo := func(j *mutJob) (same, ok bool, err error) {
		b := bases[j.t.key]
		b.once.Do(func() { b.out, b.err = diff.GoResults(pkg.Dir, res, j.t.fn.Name, goOpts, nil) })
		if b.err != nil || b.out == nil {
			return false, false, b.err
		}
		got, err := diff.GoResults(pkg.Dir, res, j.t.fn.Name, goOpts, map[string][]byte{declFile[j.t.key]: j.m.Src})
		if err != nil {
			return false, false, err
		}
		for i := range b.out {
			if i >= len(got) || got[i] != b.out[i] {
				return false, true, nil
			}
		}
		return true, true, nil
	}

	var wg sync.WaitGroup
	var mu sync.Mutex
	ch := make(chan *mutJob)
	for w := 0; w < o.jobs; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := range ch {
				j.rep.Status, j.rep.Note = checkMutant(j, lean, timeout, sameInGo)
				if o.verbose && !o.json {
					mu.Lock()
					fmt.Fprintf(stderr, "%s: %s: %s\n", j.rep.Pos, j.rep.Change, j.rep.Status)
					mu.Unlock()
				}
			}
		}()
	}
	for _, j := range jobs {
		ch <- j
	}
	close(ch)
	wg.Wait()
	for _, j := range jobs {
		if j.rep.Status == "" {
			out.same++
			continue
		}
		out.reports = append(out.reports, j.rep)
	}
	return out, nil
}

// checkMutant gives the status of a mutant, and a note.
func checkMutant(j *mutJob, lean *leanRunner, timeout time.Duration, sameInGo func(*mutJob) (bool, bool, error)) (status, note string) {
	if j.gen == "" {
		// The model did not change. If Go does not tell the mutant from
		// the function, the mutant says nothing ("" drops it).
		same, ok, err := sameInGo(j)
		if err != nil || !ok || same {
			return "", ""
		}
		return mutLost, "the model of the mutant is the model of the function, and Go gives other results: a bug of go2lean, please open an issue"
	}
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	got, err := lean.check(ctx, j.gen)
	switch {
	case ctx.Err() != nil:
		return mutKilled, "the proofs ran out of time"
	case err != nil:
		return mutKilled, "Lean stopped: " + firstLine(err.Error())
	case got[0] == "nomodel":
		return mutKilled, "the model does not build"
	case got[0] != "proved":
		return mutKilled, ""
	}
	same, ok, err := sameInGo(j)
	switch {
	case err != nil:
		return mutUnknown, "go test: " + firstLine(err.Error())
	case !ok:
		return mutUnknown, "run-diff cannot make inputs for the function, so the mutant can be equivalent"
	case same:
		return mutEquivalent, ""
	}
	return mutSurvived, ""
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	return s
}

// hasFunc tells if the translation has the function with the key.
func hasFunc(res *translate.Result, key string) bool {
	for _, fn := range res.Funcs {
		if fn.Obj != nil && objKey(fn.Obj) == key {
			return true
		}
	}
	return false
}

// declKey names a function declaration: F, or T.M for a method.
func declKey(fd *ast.FuncDecl) string {
	if fd.Recv == nil || len(fd.Recv.List) == 0 {
		return fd.Name.Name
	}
	t := fd.Recv.List[0].Type
	for {
		switch u := t.(type) {
		case *ast.StarExpr:
			t = u.X
			continue
		case *ast.ParenExpr:
			t = u.X
			continue
		case *ast.IndexExpr:
			t = u.X
			continue
		case *ast.IndexListExpr:
			t = u.X
			continue
		}
		break
	}
	if id, ok := t.(*ast.Ident); ok {
		return id.Name + "." + fd.Name.Name
	}
	return fd.Name.Name
}

// objKey is declKey for the function of a declaration.
func objKey(fn *types.Func) string {
	recv := fn.Type().(*types.Signature).Recv()
	if recv == nil {
		return fn.Name()
	}
	t := recv.Type()
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	if n, ok := types.Unalias(t).(*types.Named); ok {
		return n.Obj().Name() + "." + fn.Name()
	}
	return fn.Name()
}

// weakReason gives the reason of the //lean:weak line of a function: its
// contract says little on purpose, and mutate does not test it.
func weakReason(fd *ast.FuncDecl) (string, bool) {
	if fd.Doc == nil {
		return "", false
	}
	for _, c := range fd.Doc.List {
		if rest, ok := strings.CutPrefix(c.Text, "//lean:weak"); ok && (rest == "" || rest[0] == ' ') {
			return strings.TrimSpace(rest), true
		}
	}
	return "", false
}

// contractPos gives the position of the contract of a function: its first
// //lean:ensures line, or else its first //lean: line, or else the function.
func contractPos(fset *token.FileSet, fd *ast.FuncDecl) token.Position {
	pos := fd.Pos()
	if fd.Doc != nil {
		found := false
		for _, c := range fd.Doc.List {
			if strings.HasPrefix(c.Text, "//lean:ensures") {
				pos = c.Pos()
				break
			}
			if strings.HasPrefix(c.Text, "//lean:") && !found {
				pos, found = c.Pos(), true
			}
		}
	}
	return fset.Position(pos)
}

func posString(p token.Position, column bool) string {
	s := displayPath(p.Filename) + ":" + strconv.Itoa(p.Line)
	if column {
		s += ":" + strconv.Itoa(p.Column)
	}
	return s
}

var leanImportRE = regexp.MustCompile(`(?m)^import[ \t]+(\S+)[ \t]*\r?\n`)

// mutantLean gives the Lean file that checks the contracts of the targets
// on a model: the model gen, then the proof file of the package without its
// import of the model, then a command that prints, for target number i,
// "GO2LEAN_MUTATE i s". s is "proved" if the theorem F.correct is there and
// does not use sorry (Lean puts sorry in place of a proof that fails),
// "nomodel" if the model F is not there, and else "failed". It looks in the
// environment of the kernel: Lean checks a theorem in the background, and a
// theorem whose proof ran out of heartbeats has a name and no proof.
func mutantLean(gen, proofs, genModule, namespace string, targets []*mutTarget) string {
	var b strings.Builder
	seen := map[string]bool{genModule: true}
	for _, src := range []string{gen, proofs} {
		for _, m := range leanImportRE.FindAllStringSubmatch(src, -1) {
			if !seen[m[1]] {
				seen[m[1]] = true
				fmt.Fprintf(&b, "import %s\n", m[1])
			}
		}
	}
	b.WriteString(leanImportRE.ReplaceAllString(gen, ""))
	b.WriteString("\n")
	b.WriteString(leanImportRE.ReplaceAllString(proofs, ""))
	b.WriteString("\nopen Lean Elab Command in\nrun_cmd do\n  let kenv := (← getEnv).checked.get\n  for (i, d, t) in ([\n")
	for i, t := range targets {
		sep := ","
		if i == len(targets)-1 {
			sep = ""
		}
		fmt.Fprintf(&b, "      (%d, `%s.%s, `%s.%s.correct)%s\n", i, namespace, t.fn.Name, namespace, t.fn.Name, sep)
	}
	b.WriteString(`    ] : List (Nat × Name × Name)) do
    let s ← if (kenv.find? d).isNone then pure "nomodel"
      else if (kenv.find? t).isNone then pure "failed"
      else do
        let axs ← liftCoreM (collectAxioms t)
        pure (if axs.contains ` + "``sorryAx" + ` then "failed" else "proved")
    IO.println s!"GO2LEAN_MUTATE {i} {s}"
`)
	return b.String()
}

var mutateResultRE = regexp.MustCompile(`GO2LEAN_MUTATE (\d+) (\w+)`)

// leanRunner runs Lean on files, in the environment of a Lake project.
type leanRunner struct {
	dir, tmp, lean string
	env            []string
	mu             sync.Mutex
	n              int
}

// newLeanRunner reads the environment that lake env gives, so that it can
// run lean itself, and stop it when the time of a mutant is over.
func newLeanRunner(dir string) (*leanRunner, error) {
	cmd := exec.Command("lake", "env")
	cmd.Dir = dir
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("lake env: %v\n%s", err, stderr.String())
	}
	set := map[string]string{}
	for _, line := range strings.Split(string(out), "\n") {
		if k, v, ok := strings.Cut(strings.TrimRight(line, "\r"), "="); ok {
			set[k] = v
		}
	}
	env := os.Environ()
	for k, v := range set {
		env = append(env, k+"="+v)
	}
	lean := "lean"
	if root := set["LEAN_SYSROOT"]; root != "" {
		for _, name := range []string{"lean", "lean.exe"} {
			if f := filepath.Join(root, "bin", name); isFile(f) {
				lean = f
				break
			}
		}
	}
	tmp, err := os.MkdirTemp("", "go2lean-mutate")
	if err != nil {
		return nil, err
	}
	return &leanRunner{dir: dir, tmp: tmp, lean: lean, env: env}, nil
}

func isFile(path string) bool {
	fi, err := os.Stat(path)
	return err == nil && fi.Mode().IsRegular()
}

func (l *leanRunner) close() { os.RemoveAll(l.tmp) }

// check runs Lean on a file that mutantLean made, and gives the status of
// each target. The errors of the proofs that fail are not errors of check.
func (l *leanRunner) check(ctx context.Context, src string) (map[int]string, error) {
	l.mu.Lock()
	l.n++
	file := filepath.Join(l.tmp, fmt.Sprintf("Mutant%d.lean", l.n))
	l.mu.Unlock()
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return nil, err
	}
	defer os.Remove(file)
	cmd := exec.CommandContext(ctx, l.lean, file)
	cmd.Dir = l.dir
	cmd.Env = l.env
	cmd.WaitDelay = 5 * time.Second
	out, err := cmd.CombinedOutput()
	got := map[int]string{}
	for _, m := range mutateResultRE.FindAllSubmatch(out, -1) {
		i, _ := strconv.Atoi(string(m[1]))
		got[i] = string(m[2])
	}
	if len(got) == 0 {
		if err == nil {
			err = fmt.Errorf("no result")
		}
		return nil, fmt.Errorf("lean: %v\n%s", err, tail(string(out), 20))
	}
	return got, nil
}

// tail gives the last n lines of s.
func tail(s string, n int) string {
	lines := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}

func plural(n int, word string) string {
	if n == 1 {
		return "1 " + word
	}
	return fmt.Sprintf("%d %ss", n, word)
}

// print writes the report of a package: the mutants that survived, by
// contract.
func (r *mutatePackage) print(w io.Writer, verbose bool) {
	count := map[string]int{}
	for _, m := range r.reports {
		count[m.Status]++
	}
	fmt.Fprintf(w, "%s: %s with a proved contract, %s: %d killed, %d survived",
		displayPath(r.dir), plural(r.funcs, "function"), plural(len(r.reports), "mutant"),
		count[mutKilled], count[mutSurvived]+count[mutUnknown])
	if n := count[mutEquivalent]; n > 0 {
		fmt.Fprintf(w, ", %d probably equivalent", n)
	}
	if n := count[mutLost]; n > 0 {
		fmt.Fprintf(w, ", %d lost by the translator", n)
	}
	if n := len(r.weak); n > 0 {
		fmt.Fprintf(w, "; %s weak on purpose (//lean:weak)", plural(n, "contract"))
	}
	fmt.Fprintln(w)
	if verbose {
		for _, f := range r.weak {
			fmt.Fprintf(w, "  not tested, //lean:weak: %s\n", f)
		}
	}
	sort.Strings(r.unproved)
	for _, f := range r.unproved {
		fmt.Fprintf(w, "  skipped %s: its theorem %s.correct is not there or uses sorry\n", f, f)
	}
	group := func(title string, statuses ...string) {
		last := ""
		for _, m := range r.reports {
			ok := false
			for _, s := range statuses {
				ok = ok || m.Status == s
			}
			if !ok {
				continue
			}
			if key := m.Contract + " " + m.Func; key != last {
				fmt.Fprintf(w, "  %s: the contract of %s %s:\n", m.Contract, m.Func, title)
				last = key
			}
			fmt.Fprintf(w, "    %s: %s\n", m.Pos, m.Change)
			if m.Note != "" {
				fmt.Fprintf(w, "      (%s)\n", m.Note)
			}
		}
	}
	group("has a model that does not change, and Go gives other results, when", mutLost)
	group("still proves when", mutSurvived, mutUnknown)
	if verbose {
		group("still proves, and Go gives the same results, when", mutEquivalent)
		if r.invalid > 0 || r.same > 0 {
			fmt.Fprintf(w, "  not counted: %s that do not compile or translate, %s with the same model and the same results in Go\n",
				plural(r.invalid, "mutant"), plural(r.same, "mutant"))
		}
	}
}
