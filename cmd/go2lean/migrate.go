package main

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// Migration from the layout of go2lean v0.4.0 and earlier (issue #359): the
// Lean files were all in lean/, as lean/<Root>/Gen/<Pkg>.lean (generated)
// and lean/<Root>/Proofs/<Pkg>.lean (the proofs), with the namespace
// <Root>.<Pkg>. Now each package has <dir>/<pkg>_gen.lean and
// <dir>/<pkg>_proofs.lean, and one Lake project is next to go.mod.

// oldProof is a proof file of the old layout.
type oldProof struct {
	root, pkg string // lean/<root>/Proofs/<pkg>.lean
	path      string
}

// findOldProofs lists the proof files of the old layout in dir/lean, and the
// files below lean/<Root>/Proofs that it does not migrate (in a directory).
func findOldProofs(dir string) (found []oldProof, nested []string, err error) {
	roots, err := os.ReadDir(filepath.Join(dir, "lean"))
	if err != nil {
		return nil, nil, err
	}
	for _, r := range roots {
		if !r.IsDir() || r.Name() == ".lake" {
			continue
		}
		pdir := filepath.Join(dir, "lean", r.Name(), "Proofs")
		ents, err := os.ReadDir(pdir)
		if err != nil {
			continue
		}
		for _, e := range ents {
			p := filepath.Join(pdir, e.Name())
			switch {
			case e.IsDir():
				nested = append(nested, p)
			case strings.HasSuffix(e.Name(), ".lean"):
				found = append(found, oldProof{r.Name(), strings.TrimSuffix(e.Name(), ".lean"), p})
			}
		}
	}
	return found, nested, nil
}

// oldNames gives the names that the old go2lean may have given the package
// in its Lean modules: its name in Pascal case ("abs" is Abs), and the path
// of its directory in Pascal case ("examples/abs" is ExamplesAbs).
func oldNames(p *goPackage) []string {
	names := []string{translate.Pascal(translate.LeanPart(p.Name))}
	if rel := relPath(p); rel != "" {
		var b strings.Builder
		for _, part := range strings.Split(rel, "/") {
			b.WriteString(translate.Pascal(translate.LeanPart(part)))
		}
		if b.String() != names[0] {
			names = append(names, b.String())
		}
	}
	return names
}

// migrateProofs moves the proofs of the old layout of the Go module in dir
// to the packages' proof files. It never changes a file that is there, and
// it does not remove lean/: the person checks the result and removes it.
func migrateProofs(dir string, stdout io.Writer) error {
	if _, err := os.Stat(filepath.Join(dir, "lean", "lakefile.toml")); err != nil {
		return fmt.Errorf("-migrate: %s has no lean/lakefile.toml: there is nothing to migrate", displayPath(dir))
	}
	old, nested, err := findOldProofs(dir)
	if err != nil {
		return err
	}
	all, err := goList(dir, "./...")
	if err != nil {
		return err
	}
	// The package of each old module name: a name that two packages can
	// have is ambiguous, and no proof file is moved to either.
	byOld := map[string][]*goPackage{}
	for _, pkg := range all {
		for _, n := range oldNames(pkg) {
			byOld[n] = append(byOld[n], pkg)
		}
	}
	mapped := map[string]*goPackage{}
	for n, pkgs := range byOld {
		if len(pkgs) == 1 {
			mapped[n] = pkgs[0]
		}
	}
	sort.Slice(old, func(i, j int) bool { return old[i].path < old[j].path })
	moved, left := 0, 0
	for _, o := range old {
		pkg, ok := mapped[o.pkg]
		if !ok {
			left++
			if cands := byOld[o.pkg]; len(cands) > 1 {
				var names []string
				for _, c := range cands {
					names = append(names, c.ImportPath)
				}
				sort.Strings(names)
				fmt.Fprintf(stdout, "%s: not migrated: %s is the name of more than one package (%s); move it by hand\n", displayPath(o.path), o.pkg, strings.Join(names, ", "))
			} else {
				fmt.Fprintf(stdout, "%s: not migrated: no package of this module is named %s; move it by hand\n", displayPath(o.path), o.pkg)
			}
			continue
		}
		dst := filepath.Join(pkg.Dir, translate.ProofFileName(pkg.Name))
		if _, err := os.Stat(dst); err == nil {
			left++
			fmt.Fprintf(stdout, "%s: not migrated: %s is there already (made by gen? delete it if it is only stubs, and run init -migrate again)\n", displayPath(o.path), displayPath(dst))
			continue
		} else if !errors.Is(err, os.ErrNotExist) {
			return err
		}
		b, err := os.ReadFile(o.path)
		if err != nil {
			return err
		}
		src, unknown := rewriteOldProof(string(b), o.root, mapped)
		if err := writeFile(dst, src); err != nil {
			return err
		}
		moved++
		fmt.Fprintf(stdout, "%s → %s\n", displayPath(o.path), displayPath(dst))
		for _, u := range unknown {
			fmt.Fprintf(stdout, "  warning: %s refers to %s, which is not a package of this module: change it by hand\n", displayPath(dst), u)
		}
	}
	for _, n := range nested {
		left++
		fmt.Fprintf(stdout, "%s: not migrated: a directory; move its files by hand\n", displayPath(n))
	}
	fmt.Fprintf(stdout, "\n%d proof file(s) moved, %d left.\n", moved, left)
	fmt.Fprintf(stdout, "The old files in %s are not removed or changed. Next:\n"+
		"  go2lean gen ./...     (it keeps your proofs and adds a stub for each new function)\n"+
		"  go2lean check ./...   (fix what the new names changed, then git rm -r lean)\n",
		displayPath(filepath.Join(dir, "lean")))
	return nil
}

// rewriteOldProof changes the Lean names of the old layout in a proof file
// to those of the new one: Root.Gen.X, Root.Proofs.X and Root.X, for each
// package X of the module. It also gives the old names of Gen and Proofs
// modules that no package of the module has.
func rewriteOldProof(src, root string, pkgs map[string]*goPackage) (string, []string) {
	re := regexp.MustCompile(`\b` + regexp.QuoteMeta(root) + `\.(?:(Gen|Proofs)\.)?([A-Za-z0-9_]+)\b`)
	seen := map[string]bool{}
	var unknown []string
	out := re.ReplaceAllStringFunc(src, func(m string) string {
		sub := re.FindStringSubmatch(m)
		pkg, ok := pkgs[sub[2]]
		if !ok {
			if sub[1] != "" && !seen[m] {
				seen[m] = true
				unknown = append(unknown, m)
			}
			return m
		}
		n := pkg.names()
		switch sub[1] {
		case "Gen":
			return n.GenModule
		case "Proofs":
			return n.ProofModule
		}
		return n.Namespace
	})
	return out, unknown
}
