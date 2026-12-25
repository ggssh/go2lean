// Command go2lean translates Go source code into Lean 4, so that you can prove
// that a Go program is correct.
package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"

	"github.com/kitproj/go2lean/internal/diff"
	"github.com/kitproj/go2lean/internal/explore"
	"github.com/kitproj/go2lean/internal/translate"
)

const usage = `go2lean translates Go into Lean 4 for verification.

Usage:
  go2lean init [-migrate]        make a Lake project that uses the Go2Lean library
  go2lean gen [flags] dir...     translate the Go package in each dir
  go2lean check [flags] dir...   gen, then build the Lean project and check the proofs
  go2lean lock [flags] dir...    write contracts.lock, the contracts that check holds the code to
  go2lean needs [flags] dir...   list the library code with no model and the unsupported constructs
  go2lean run-diff [flags] dir... run the Go code and the Lean model on the same inputs
  go2lean coverage [flags] f.tsv... add the -coverage-tsv files of run-diff, and compare with a baseline
  go2lean explore [flags] dir...  search the concurrent programs (//lean:system) for a deadlock, a panic, a data race or a false //lean:always
  go2lean refute [flags] dir.F args...  prove that the contract of F is false for the inputs
  go2lean mutate [flags] dir...  change the Go code and list the changes that the contracts do not catch
  go2lean version                print the version

lock writes contracts.lock next to go.mod: the text of each //lean:requires,
ensures, always, may_panic, trusted and weak line, the signature of each
function that has one, and the body of each //lean:trusted function. check
fails when the code differs from it (a contract removed, a function made
trusted or may_panic, a changed signature), and lists each change with its Go
position. A changed requires or ensures line passes if Lean proves that the
new contract is at least as strong as the locked one (old.requires implies
new.requires, and old.requires and new.ensures imply old.ensures), and fails
otherwise. A new contract is reported and does not fail. A person accepts a
change by running lock again and committing the file; protect it with a
CODEOWNERS rule (docs/agents.md). check -no-lock turns the comparison off.
Without a lock file, check says how to make one.

init makes the Lake project of the Go module, next to go.mod: lakefile.toml
and lean-toolchain. With -migrate, it also moves the proof files of the layout of
go2lean v0.4.0 and earlier (lean/<Root>/Proofs/<Pkg>.lean) next to the Go files and
changes their imports and namespaces; it does not overwrite a file or remove lean/.
Run it before the first gen. For a package "abs" in the directory abs, gen writes:
  abs/abs_gen.lean      the model and the contracts (overwritten each time)
  abs/abs_proofs.lean   the proofs (made one time; new functions get a stub)
and adds their Lean modules to the roots of lakefile.toml. check builds the
proofs of the packages, and what they import, and checks their axioms.

needs looks at the code that check translates (the code that the contracts
reach), and does not stop at the first error. It counts the uses that share
memory by the rule of docs/design/shared-memory.md that would accept them.
Its flags:
  -all    look at all the code of the packages, with or without contracts
  -json   print JSON

run-diff also runs each concurrent program (//lean:system) in Go, -runs times,
in different schedules and with the race detector for half of the runs. Each
outcome (a panic, a deadlock, a data race, the variables at the end) must be
one that the model has. It samples schedules: it can show that a model is
wrong, not that it is right.

run-diff calls each function of the package with inputs that it makes, in Go
and in the Lean model, and compares the results and the panics. A parameter
that is a pointer to a type marked //lean:heap gets a heap of nodes: nil, the
same node as another pointer argument (an alias), or a new node, whose
pointer fields are nil, a new node or a node that another field points to (a
shared tail). A node points only to nodes made before it, so the heap has no
cycle and no back pointer, which the contracts about lists assume. Go builds
the same nodes with &T{...}. After the call both sides print the result and
the nodes that the pointer arguments and results reach, numbered in the order
of a walk (T#0{1 T#1{2 nil}}, T#0 again for a node seen twice), so a write
that the model loses or an alias that it breaks is a difference. A function
whose pointer type has a field that the test cannot make (a map or an array of
pointers, a float) is skipped, with the reason.

refute takes a function F (or a method T.M) of the package in dir, as
./mypkg.F, and Go literals for its parameters (the receiver first; the
arguments of a ... parameter one by one). It runs gen, runs the call in Go
and in the Lean model, and proves with Lean the theorem F.refuted : ¬ F.spec.
It exits with 0 if Lean proved the theorem. A parameter that is a pointer to
a //lean:heap type is nil, &T{...} (a new node; a pointer field can be
&T{...} or nil too), or the name of a node that -cell declared. The initial
heap is these nodes, and the theorem is about it. A node points only to the
nodes declared before it. Its flags:
  -keep            write the theorem to dir/<pkg>_refute.lean
  -cell name=&T{...}  make a node that arguments and later nodes can name, so
                   that two pointers are one node (an alias) or two lists
                   share a tail; it can be repeated. For example:
                   -cell 't=&Node{Val: 3}' -cell 'a=&Node{Val: 1, next: t}'
                   ./stack.Push a 42

mutate measures how much the contracts say. For each function with a proved
contract, it makes mutants: copies with one small change (< for <=, + for -,
an index one more, an if condition negated, a statement deleted, a result
that is the zero value). It runs the proofs of the package on the model of
each mutant. A mutant that still meets the contract survived, and mutate
prints it next to the contract: the contract is probably too weak. A survivor
that gives the same results as the function in Go, on the inputs of run-diff,
is counted as probably equivalent and not printed. Nothing in the package
directory changes. It does not test a function with //lean:weak and a reason:
its contract says little on purpose. Each mutant costs a run of the proofs of the package. It
exits with 1 if a mutant survived. Its flags:
  -max n       mutants for each function (default 10; 0 for all)
  -run regexp  only the functions with a name that matches
  -timeout d   the time for the proofs of one mutant; after it the mutant is
               killed (default: 3 times the time of the proofs, and 30s)
  -j n         mutants to check at one time (default: half of the CPUs)
  -cases n     inputs to compare a survivor with the function in Go (default 200)
  -v           print each mutant, and the probably equivalent ones
  -json        print JSON: each mutant with its status

Flags:
`

var version = "dev"

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		fmt.Fprint(stderr, usage)
		return 2
	}
	switch args[0] {
	case "run-diff", "explore", "needs", "gen", "check", "refute", "mutate", "lock":
		// Before the go command runs: it would switch to the newer Go of
		// the module, and go2lean could not read its export data (#112).
		if err := checkGoVersion(args[1:]); err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
	}
	switch args[0] {
	case "version":
		fmt.Fprintln(stdout, buildVersion())
		return 0
	case "help", "-h", "--help":
		fmt.Fprint(stdout, usage)
		flags(io.Discard).SetOutput(stdout)
		fs := flags(stdout)
		fs.PrintDefaults()
		fmt.Fprintln(stdout, "\nHow to write contracts and fix proofs (for people and coding agents):\n  "+docsURL())
		return 0
	case "init":
		fs := flags(stderr)
		migrate := fs.Bool("migrate", false, "init: move the proofs of the old layout (lean/<Root>/Proofs/<Pkg>.lean, go2lean v0.4.0 and earlier) to <dir>/<pkg>_proofs.lean; nothing is overwritten or removed")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		dir, modPath, err := moduleRoot(".")
		if err == nil {
			err = initProject(dir, modPath, stdout)
		}
		if err == nil && *migrate {
			err = migrateProofs(dir, stdout)
		}
		if err != nil {
			fmt.Fprintln(stderr, "go2lean init:", err)
			return 1
		}
		return 0
	case "run-diff":
		fs := flags(stderr)
		leanDir := fs.String("lean", "", leanHelp+", with Go2Lean built")
		cases := fs.Int("cases", 40, "inputs for each function")
		seed := fs.Int64("seed", 1, "the seed of the random inputs")
		runs := fs.Int("runs", 200, "run-diff: runs in Go of each concurrent program (//lean:system); 0 for none")
		coverage := fs.Bool("coverage", false, "run-diff: print for each model of the library the calls that reached it and the calls that compared a result with Go")
		baseline := fs.String("coverage-baseline", "", "run-diff: a file of models that must have a compared call; fail if one has none (see -coverage-write)")
		write := fs.String("coverage-write", "", "run-diff: write the models that have a compared call to this file")
		requireTarget := fs.Bool("require-target-go", false, "run-diff: fail, and do not run, if the models of the package depend on the Unicode tables and the go command has another Unicode version than the models ("+translate.TargetUnicode+", Go "+translate.TargetGo+")")
		tsv := fs.String("coverage-tsv", "", "run-diff: write the counts of each model (reached, compared, unknown, differed) to this TSV file, for go2lean coverage")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if err := defaultLeanDir(leanDir); err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		dirs, err := packageDirs(fs.Args())
		if err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		code := 0
		for _, dir := range dirs {
			if *runs <= 0 {
				*runs = -1 // 0 is the default in diff.Options
			}
			rep, err := diff.Run(dir, diff.Options{LeanDir: *leanDir, Cases: *cases, Seed: *seed, Runs: *runs, RequireTargetGo: *requireTarget})
			if err != nil {
				fmt.Fprintf(stderr, "%s: %v\n", dir, err)
				code = 1
				continue
			}
			rep.Print(stdout, dir)
			if *coverage {
				rep.PrintCoverage(stdout)
			}
			if *tsv != "" {
				f, err := os.Create(*tsv)
				if err == nil {
					err = rep.Table().WriteTSV(f, "go2lean run-diff -coverage-tsv "+dir)
					if cerr := f.Close(); err == nil {
						err = cerr
					}
				}
				if err != nil {
					fmt.Fprintf(stderr, "%s: %v\n", dir, err)
					code = 1
				}
			}
			if *write != "" {
				if err := os.WriteFile(*write, []byte(rep.BaselineText()), 0o644); err != nil {
					fmt.Fprintf(stderr, "%s: %v\n", dir, err)
					code = 1
				}
			}
			if *baseline != "" {
				bad, err := rep.CheckBaseline(*baseline)
				if err != nil {
					fmt.Fprintf(stderr, "%s: %v\n", dir, err)
					code = 1
				}
				for _, m := range bad {
					fmt.Fprintf(stdout, "  coverage lost: %s had a compared call, and has none\n", m)
					code = 1
				}
			}
			if len(rep.Mismatches) > 0 || len(rep.Failed) > 0 || rep.SystemsDiffer() {
				code = 1
			}
		}
		return code
	case "coverage":
		return coverageCmd(args[1:], stdout, stderr)
	case "refute":
		fs := flags(stderr)
		keep := fs.Bool("keep", false, "refute: write the theorem to <dir>/<pkg>_refute.lean")
		var cells []string
		fs.Func("cell", "refute: a node of the heap, name=&T{...}, that the arguments and later nodes can name (can be repeated)", func(s string) error {
			cells = append(cells, s)
			return nil
		})
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintln(stderr, "go2lean refute: no function: write dir.F and the arguments, such as ./mypkg.F 1 '\"a\"'")
			return 2
		}
		rest := fs.Args()[1:]
		if len(rest) > 0 && rest[0] == "--" {
			// go2lean refute F -- -1: the flags end at F, and -- only
			// separates the arguments, as in other commands.
			rest = rest[1:]
		}
		code, err := refute(fs.Arg(0), rest, cells, *keep, stdout)
		if err != nil {
			fmt.Fprintf(stderr, "go2lean refute: %v\n", err)
		}
		return code
	case "mutate":
		fs := flags(stderr)
		o := mutateOptions{}
		fs.IntVar(&o.max, "max", 10, "mutate: mutants for each function (0 for all)")
		run := fs.String("run", "", "mutate: only the functions with a name that matches the regexp")
		fs.DurationVar(&o.timeout, "timeout", 0, "mutate: the time for the proofs of one mutant (default: 3 times the time of the proofs, and 30s)")
		fs.IntVar(&o.jobs, "j", max(1, runtime.NumCPU()/2), "mutate: mutants to check at one time")
		fs.IntVar(&o.cases, "cases", 200, "mutate: inputs to compare a survivor with the function in Go")
		fs.BoolVar(&o.verbose, "v", false, "mutate: print each mutant, and the probably equivalent ones")
		fs.BoolVar(&o.json, "json", false, "print JSON")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintln(stderr, "go2lean mutate: no package directories")
			return 2
		}
		if *run != "" {
			re, err := regexp.Compile(*run)
			if err != nil {
				fmt.Fprintf(stderr, "go2lean mutate: -run: %v\n", err)
				return 2
			}
			o.run = re
		}
		if o.jobs < 1 {
			o.jobs = 1
		}
		code, err := mutateCmd(fs.Args(), o, stdout, stderr)
		if err != nil {
			fmt.Fprintf(stderr, "go2lean mutate: %v\n", err)
		}
		return code
	case "explore":
		fs := flags(stderr)
		leanDir := fs.String("lean", "", leanHelp+", with Go2Lean built")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if err := defaultLeanDir(leanDir); err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		dirs, err := packageDirs(fs.Args())
		if err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		code := 0
		for _, dir := range dirs {
			results, err := explore.Run(dir, *leanDir)
			if err != nil {
				fmt.Fprintf(stderr, "%s: %v\n", dir, err)
				code = 1
				continue
			}
			for _, r := range results {
				fmt.Fprintf(stdout, "%s: %s: %s", dir, r.System, r.Output)
				if !r.OK {
					code = 1
				}
			}
		}
		return code
	case "lock":
		fs := flags(stderr)
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintln(stderr, "go2lean lock: no package directories")
			return 2
		}
		if err := lockCmd(fs.Args(), stdout); err != nil {
			fmt.Fprintf(stderr, "go2lean lock: %v\n", err)
			return 1
		}
		return 0
	case "needs":
		fs := flags(stderr)
		all := fs.Bool("all", false, "look at all the code of the packages, with or without contracts")
		asJSON := fs.Bool("json", false, "print JSON")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintln(stderr, "go2lean needs: no package directories")
			return 2
		}
		dirs, err := listPackageDirs(fs.Args(), *all)
		if err != nil {
			fmt.Fprintf(stderr, "go2lean needs: %v\n", err)
			return 1
		}
		if !needs(dirs, translate.Options{Version: buildVersion(), All: *all, Session: translate.NewSession()}, *asJSON, stdout) {
			return 1
		}
		return 0
	case "gen", "check":
		fs := flags(stderr)
		lib := fs.Bool("lib", false, "gen: translate a copy of a standard library package in std/ into the Go2Lean library in lean/ (only in the go2lean repository)")
		noLock := fs.Bool("no-lock", false, "check: do not compare the contracts with contracts.lock (for local work)")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintf(stderr, "go2lean %s: no package directories\n", args[0])
			return 2
		}
		if *lib {
			if args[0] == "check" {
				fmt.Fprintln(stderr, "go2lean check: -lib is only for gen; run lake build in lean/")
				return 2
			}
			for _, dir := range fs.Args() {
				if err := genLib(dir, stdout); err != nil {
					fmt.Fprintln(stderr, err)
					return 1
				}
			}
			return 0
		}
		pkgs, err := goPackages(fs.Args())
		if err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		var pending []*lockCmp
		if args[0] == "check" && !*noLock {
			pending, err = checkLock(fs.Args(), stdout, stderr)
			if err != nil {
				fmt.Fprintf(stderr, "go2lean check: %v\n", err)
				return 1
			}
		}
		if err := genAndCheck(pkgs, args[0] == "check", stdout, stderr); err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		// A changed contract that is as strong or stronger passes (version 2
		// of the lock, issue #300): Lean proves it, on the model that was just
		// built.
		if n, err := checkStronger(pending, stdout, stderr); err != nil {
			fmt.Fprintf(stderr, "go2lean check: %v\n", err)
			return 1
		} else if n > 0 {
			fmt.Fprintf(stderr, "go2lean check: %d contracts differ from %s and are not shown to be at least as strong. If a person accepts them, they run go2lean lock and commit it; an agent must not. To work locally, pass -no-lock\n", n, lockFile)
			return 1
		}
		return 0
	default:
		fmt.Fprintf(stderr, "go2lean: unknown command %q\n\n%s", args[0], usage)
		return 2
	}
}

const leanHelp = "the Lake project directory (default: the directory of go.mod)"

// defaultLeanDir sets the Lake project directory if it is not set: the root
// of the Go module of the current directory.
func defaultLeanDir(leanDir *string) error {
	if *leanDir != "" {
		return nil
	}
	dir, _, err := moduleRoot(".")
	if err != nil {
		return err
	}
	if _, err := os.Stat(filepath.Join(dir, "lakefile.toml")); err != nil {
		if _, err := os.Stat(filepath.Join(dir, "lean", "lakefile.toml")); err == nil {
			return errOldLayout(dir)
		}
	}
	*leanDir = dir
	return nil
}

func flags(out io.Writer) *flag.FlagSet {
	fs := flag.NewFlagSet("go2lean", flag.ContinueOnError)
	fs.SetOutput(out)
	return fs
}

// genLib translates a copy of a standard library package in std/ into the
// Go2Lean library: lean/Go2Lean/Gen/<Module>.lean, and a stub of
// lean/Go2Lean/Proofs/<Module>.lean.
func genLib(dir string, stdout io.Writer) error {
	res, err := translate.Dir(dir, translate.Options{Lib: true, Version: buildVersion()})
	if err != nil {
		return err
	}
	root, _, err := moduleRoot(dir)
	if err != nil {
		return err
	}
	file := func(m string) string {
		return filepath.Join(root, "lean", filepath.FromSlash(strings.ReplaceAll(m, ".", "/"))+".lean")
	}
	genPath, proofPath := file(res.GenModule), file(res.ProofModule)
	if err := writeFile(genPath, res.Gen); err != nil {
		return err
	}
	old, err := os.ReadFile(proofPath)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if proofs := translate.ProofFile(res, string(old)); proofs != string(old) {
		if err := writeFile(proofPath, proofs); err != nil {
			return err
		}
	}
	fmt.Fprintf(stdout, "%s → %s\n", dir, displayPath(genPath))
	return nil
}

func writeFile(path, content string) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(content), 0o644)
}
