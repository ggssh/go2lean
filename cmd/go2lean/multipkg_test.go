package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestMultiPkg runs go2lean on the module in testdata/multipkg, whose
// packages use each other (issue #146). A use of a type or a function that
// the model of the other package leaves out is an error of gen, with the
// reason, not Lean that does not build. check and refute of one package
// make the models of the packages of the module that it imports.
func TestMultiPkg(t *testing.T) {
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
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "multipkg"), mod); err != nil {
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
	// Use this copy of the library in place of the one on GitHub.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	// a.Conn has a channel, so the model of a leaves it out, and its
	// method N. Each use in b is an error at the use, with the reason.
	out, code := go2lean("gen", "./b")
	for _, w := range []string{
		"b.go:8:9: unsupported: a.Conn is left out of the model of package example.com/multipkg/a (a.go:7:6: unsupported: channels)",
		"b.go:14:45: unsupported: a.Conn.N is left out of the model of package example.com/multipkg/a (a.go:13:9: it uses Conn, which is left out (a.go:7:6: unsupported: channels))",
		"Make it translate in package a, or use it only in the bodies of functions with //lean:trusted",
	} {
		if code != 1 || !strings.Contains(out, w) {
			t.Errorf("gen ./b = %d: no %q in:\n%s", code, w, out)
		}
	}
	if _, err := os.Stat("b/b_gen.lean"); err == nil {
		t.Errorf("gen ./b wrote b/b_gen.lean")
	}
	// A package with no model: each use is an error, and its model is not
	// imported.
	out, code = go2lean("gen", "./usesstrict")
	if w := "usesstrict.go:9:32: unsupported: strict.Zero is in package example.com/multipkg/strict, which does not translate (strict.go:9:1: unsupported: channels)"; code != 1 || !strings.Contains(out, w) {
		t.Errorf("gen ./usesstrict = %d: no %q in:\n%s", code, w, out)
	}

	// check of c makes the model of a, which c imports, and builds it.
	out, code = go2lean("check", "./c")
	if code != 0 || !strings.Contains(out, "checked 1 contracts, 0 without a proof") {
		t.Fatalf("check ./c = %d:\n%s", code, out)
	}
	for _, f := range []string{"a/a_gen.lean", "a/a_proofs.lean"} {
		if _, err := os.Stat(f); err != nil {
			t.Errorf("check ./c did not make %s: %v", f, err)
		}
	}
	if lf := readFile(t, "lakefile.toml"); !strings.Contains(lf, `"a.a_gen",`) {
		t.Errorf("lakefile.toml has no root a.a_gen:\n%s", lf)
	}

	// refute of d, with no model of a yet: it makes it too.
	for _, f := range []string{"a/a_gen.lean", "a/a_proofs.lean"} {
		if err := os.Remove(f); err != nil {
			t.Fatal(err)
		}
	}
	out, code = go2lean("refute", "./d.Next", "150")
	if code != 0 || !strings.Contains(out, "Lean proved Next.refuted : ¬ Next.spec, by decide.") {
		t.Errorf("refute ./d.Next 150 = %d:\n%s", code, out)
	}
}
