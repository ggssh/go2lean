package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestLeanTokensUpToDate checks that translate.LeanTokenWords, the words that
// leanName escapes, are the tokens of the Lean parser that read like an
// identifier, for the Lean of this repository: the list is the output of
// lean/scripts/DumpTokens.lean. A new Lean, or a notation in the library,
// that adds a token fails this test until the list is made again.
func TestLeanTokensUpToDate(t *testing.T) {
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
	cmd := exec.Command("lake", "env", "lean", "--run", "scripts/DumpTokens.lean")
	cmd.Dir = filepath.Join(repo, "lean")
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("DumpTokens: %v", err)
	}
	ident := regexp.MustCompile(`^[A-Za-zλ_][A-Za-z0-9_]*$`)
	var want []string
	for _, tok := range strings.Split(string(out), "\n") {
		if ident.MatchString(tok) && tok != "_" {
			want = append(want, tok)
		}
	}
	if !slices.Equal(want, translate.LeanTokenWords) {
		var missing, extra []string
		for _, w := range want {
			if !slices.Contains(translate.LeanTokenWords, w) {
				missing = append(missing, w)
			}
		}
		for _, w := range translate.LeanTokenWords {
			if !slices.Contains(want, w) {
				extra = append(extra, w)
			}
		}
		t.Errorf("internal/translate/leantokens.go is not the list of tokens of Lean: it lacks %v and has %v too many; make it again with `cd lean && lake env lean --run scripts/DumpTokens.lean`", missing, extra)
	}
}

// TestLeanKeywordNames runs go2lean check, run-diff and refute on a package
// whose names are Lean tokens (issue #364): a parameter, a local, a range
// variable, a struct field, a type and a function. The contracts name them as
// Go does, and the output of run-diff and refute shows the Go names.
func TestLeanKeywordNames(t *testing.T) {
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
	mod := t.TempDir()
	if err := writeFile(filepath.Join(mod, "go.mod"), "module example.com/kw\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	src := `package p

type extends struct {
	matches int
	using   int
}

//lean:ensures result >= 0
func Local(s string) int {
	matches := []string{s}
	return len(matches)
}

//lean:requires matches >= 0
//lean:ensures result >= 0
func Param(matches int) int { return max(matches, 0) }

//lean:ensures result >= 0
func Field(t extends) int { return max(t.matches+t.using, 0) }

//lean:ensures result.using >= 0
func Make(matches, using int) extends { return extends{matches, max(using, 0)} }

//lean:requires matches >= 0
//lean:ensures result != 5
func Bad(matches int) int { return matches }

//lean:requires returns(matches(using))
func Apply(matches func(int) int, using int) int { return matches(using) }
`
	if err := os.MkdirAll(filepath.Join(mod, "p"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := writeFile(filepath.Join(mod, "p", "p.go"), src); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, int) {
		t.Helper()
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	// Bad has a wrong contract on purpose: check must name it by its Go
	// name, and the others must be proved.
	out, code := go2lean("check", "-no-lock", "./p")
	if code == 0 || !strings.Contains(out, "p/p.go:") || !strings.Contains(out, "Bad: the proof of its contract failed") {
		t.Errorf("check = %d:\n%s", code, out)
	}
	for _, f := range []string{"Local", "Param", "Field", "Make", "Apply"} {
		if strings.Contains(out, f+": the proof of its contract failed") {
			t.Errorf("check: the contract of %s is not proved:\n%s", f, out)
		}
	}
	if strings.Contains(out, "does not compile") {
		t.Errorf("check: the model does not compile:\n%s", out)
	}

	out, code = go2lean("run-diff", "./p")
	if code != 0 || !strings.Contains(out, "0 with different results") {
		t.Errorf("run-diff = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./p.Bad", "5")
	if code != 0 || !strings.Contains(out, "Bad(5)") || !strings.Contains(out, "The contract of Bad is false for this input") {
		t.Errorf("refute Bad = %d:\n%s", code, out)
	}
	out, code = go2lean("refute", "./p.Make", "1", "-3")
	if code != 1 || !strings.Contains(out, "Make(1, -3)") || !strings.Contains(out, "{1 0}") {
		t.Errorf("refute Make = %d:\n%s", code, out)
	}
}
