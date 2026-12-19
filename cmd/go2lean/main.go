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
	"strings"

	"github.com/kitproj/go2lean/internal/diff"
	"github.com/kitproj/go2lean/internal/explore"
	"github.com/kitproj/go2lean/internal/translate"
)

const usage = `go2lean translates Go into Lean 4 for verification.

Usage:
  go2lean init [flags]           make a Lake project that uses the Go2Lean library
  go2lean gen [flags] dir...     translate the Go package in each dir
  go2lean check [flags] dir...   gen, then build the Lean project and check the proofs
  go2lean needs [flags] dir...   list the library code with no model and the unsupported constructs
  go2lean run-diff [flags] dir... run the Go code and the Lean model on the same inputs
  go2lean explore [flags] dir...  search the concurrent programs (//lean:system) for a deadlock, a panic, a data race or a false //lean:always
  go2lean refute [flags] dir.F args...  prove that the contract of F is false for the inputs
  go2lean version                print the version

init makes the Lake project of the Go module, next to go.mod: lakefile.toml
and lean-toolchain. For a package "abs" in the directory abs, gen writes:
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

refute takes a function F (or a method T.M) of the package in dir, as
./mypkg.F, and Go literals for its parameters (the receiver first; the
arguments of a ... parameter one by one). It runs gen, runs the call in Go
and in the Lean model, and proves with Lean the theorem F.refuted : ¬ F.spec.
It exits with 0 if Lean proved the theorem. Its flags:
  -keep   write the theorem to dir/<pkg>_refute.lean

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
	case "run-diff", "explore", "needs", "gen", "check", "refute":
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
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		dir, modPath, err := moduleRoot(".")
		if err == nil {
			err = initProject(dir, modPath, stdout)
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
			rep, err := diff.Run(dir, diff.Options{LeanDir: *leanDir, Cases: *cases, Seed: *seed})
			if err != nil {
				fmt.Fprintf(stderr, "%s: %v\n", dir, err)
				code = 1
				continue
			}
			rep.Print(stdout, dir)
			if len(rep.Mismatches) > 0 {
				code = 1
			}
		}
		return code
	case "refute":
		fs := flags(stderr)
		keep := fs.Bool("keep", false, "refute: write the theorem to <dir>/<pkg>_refute.lean")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintln(stderr, "go2lean refute: no function: write dir.F and the arguments, such as ./mypkg.F 1 '\"a\"'")
			return 2
		}
		code, err := refute(fs.Arg(0), fs.Args()[1:], *keep, stdout)
		if err != nil {
			fmt.Fprintf(stderr, "go2lean refute: %v\n", err)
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
		if !needs(dirs, translate.Options{Version: buildVersion(), All: *all}, *asJSON, stdout) {
			return 1
		}
		return 0
	case "gen", "check":
		fs := flags(stderr)
		lib := fs.Bool("lib", false, "gen: translate a copy of a standard library package in std/ into the Go2Lean library in lean/ (only in the go2lean repository)")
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
		if err := genAndCheck(pkgs, args[0] == "check", stdout, stderr); err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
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
