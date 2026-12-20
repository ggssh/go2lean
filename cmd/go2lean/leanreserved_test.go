package main

import (
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

var (
	leanDocRE   = regexp.MustCompile(`(?s)/-.*?-/|--[^\n]*|"(?:[^"\\]|\\.)*"`)
	leanIdentRE = regexp.MustCompile(`(?:^|[^.\w'«»])([A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)`)
	// What a model binds or declares in itself: the names after these
	// words, the names in a binder (x y : T), and the fields.
	leanDeclRE   = regexp.MustCompile(`(?:\b(?:def|abbrev|structure|inductive|theorem|instance|class|let|mut|fun|∀|∃)\s+(?:mut\s+)?|\|\s*\.?)([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)`)
	leanBinderRE = regexp.MustCompile(`[({\[]([A-Za-z_][\w']*(?:\s+[A-Za-z_][\w']*)*)\s*:`)
	leanFieldRE  = regexp.MustCompile(`(?m)^\s+([A-Za-z_][\w']*)\s*:`)
)

// TestLeanReservedNames checks translate.LeanReservedNames (issues #390,
// #549): every name that a generated model of this repository (the goldens,
// the examples and the library) writes without a namespace, and that Lean
// reads as a name of the library or of the prelude, is in the list. A Go
// declaration of such a name would hide it in `namespace p`, so leanName
// writes it with a prime. A model that uses a new name of the library
// without a qualifier fails this test until the name is added.
func TestLeanReservedNames(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	// The names that each model uses, and the name of the first file.
	uses := map[string]string{}
	for _, root := range []string{"internal", "examples", "lean/Go2Lean/Gen"} {
		filepath.WalkDir(filepath.Join(repo, root), func(p string, d fs.DirEntry, err error) error {
			if err != nil || d.IsDir() || !(strings.HasSuffix(p, "_gen.lean") || filepath.Base(p) == "expected.lean" || strings.Contains(p, "/lean/Go2Lean/Gen/")) {
				return nil
			}
			b, err := os.ReadFile(p)
			if err != nil {
				return nil
			}
			src := leanDocRE.ReplaceAllString(string(b), " ")
			bound := map[string]bool{}
			for _, re := range []*regexp.Regexp{leanDeclRE, leanBinderRE, leanFieldRE} {
				for _, m := range re.FindAllStringSubmatch(src, -1) {
					for _, w := range strings.Fields(m[1]) {
						bound[w] = true
						bound[strings.SplitN(w, ".", 2)[0]] = true
					}
				}
			}
			for _, m := range leanIdentRE.FindAllStringSubmatch(src, -1) {
				// Lean reads Bytes.equal as p.Bytes and a field access
				// first, so only the first part of the name matters.
				n := strings.SplitN(m[1], ".", 2)[0]
				if !bound[n] {
					if _, ok := uses[n]; !ok {
						uses[n], _ = filepath.Rel(repo, p)
					}
				}
			}
			return nil
		})
	}
	var in []string
	for n := range uses {
		in = append(in, n)
	}
	sort.Strings(in)
	cmd := exec.Command("lake", "env", "lean", "--run", "scripts/ResolveNames.lean")
	cmd.Dir = filepath.Join(repo, "lean")
	cmd.Stdin = strings.NewReader(strings.Join(in, "\n") + "\n")
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("ResolveNames: %v", err)
	}
	for _, n := range strings.Fields(string(out)) {
		if !slices.Contains(translate.LeanReservedNames, n) && !slices.Contains(translate.LeanNamespaceNames, n) && !leanReservedOK[n] {
			t.Errorf("%s (first used in %s) is a name of Lean or of the library that a model writes without a namespace, but it is not in translate.LeanReservedNames: a Go declaration with that name would hide it", n, uses[n])
		}
	}
}

// leanReservedOK are the names that the test finds and that no Go name can
// hide: a name that is a binder of the model that the test does not see as one.
var leanReservedOK = map[string]bool{"deriving": true}
