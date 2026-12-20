package main

import (
	"bytes"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestLeanPart(t *testing.T) {
	for in, want := range map[string]string{
		"mathx": "mathx", "go-toml": "go_toml", "yaml.v3": "yaml_v3", "2d": "_2d",
		"end": "end_", "fun": "fun_", "Lean": "Lean_", "Go2Lean": "Go2Lean_",
		"a~b": "a_b", "_x": "_x", "héllo": "héllo",
	} {
		if got := translate.LeanPart(in); got != want {
			t.Errorf("LeanPart(%q) = %q, want %q", in, got, want)
		}
	}
	for _, tc := range []struct{ rel, pkg, gen, ns string }{
		{"examples/abs", "abs", "examples.abs.abs_gen", "examples.abs"},
		{"", "mathx", "mathx_gen", "mathx"},
		{"go-toml/x", "x", "«go-toml».x.x_gen", "go_toml.x"},
		{"2d/end", "end", "«2d».«end».end_gen", "_2d.end_"},
		{"yaml.v3", "yaml", "«yaml.v3».yaml_gen", "yaml_v3"},
	} {
		n := translate.PackageNames(tc.rel, tc.pkg)
		if n.GenModule != tc.gen || n.Namespace != tc.ns {
			t.Errorf("PackageNames(%q, %q) = %+v, want %s and %s", tc.rel, tc.pkg, n, tc.gen, tc.ns)
		}
		if rawModule(n.GenModule) != strings.TrimPrefix(tc.rel+"/"+tc.pkg+"_gen", "/") {
			t.Errorf("rawModule(%s) = %s", n.GenModule, rawModule(n.GenModule))
		}
	}
}

func TestSaveRoots(t *testing.T) {
	src := "name = \"m\"\n\n[[lean_lib]]\nname = \"Verify\"\nroots = []\n"
	dir := t.TempDir()
	path := filepath.Join(dir, "lakefile.toml")
	if err := writeFile(path, src); err != nil {
		t.Fatal(err)
	}
	p := &project{dir: dir, roots: []string{"b.b_gen", "«a-b».a_gen"}}
	if err := p.saveRoots(); err != nil {
		t.Fatal(err)
	}
	p.roots = []string{"b.b_gen", "c.c_gen"}
	if err := p.saveRoots(); err != nil {
		t.Fatal(err)
	}
	want := "name = \"m\"\n\n[[lean_lib]]\nname = \"Verify\"\nroots = [\n  \"b.b_gen\",\n  \"c.c_gen\",\n  \"«a-b».a_gen\",\n]\n"
	if got := readFile(t, path); got != want {
		t.Errorf("lakefile.toml:\n%s\nwant:\n%s", got, want)
	}
}

// TestLayout runs go2lean init, gen and check on the module in
// testdata/layout (issue #110). Its packages are in directories whose names
// are not Lean names (go-toml, yaml.v3, 2d, end), and two of them have one
// name (a/util and b/util), which a third package calls. Each package gets
// its Lean files next to its Go files, and lake builds them.
func TestLayout(t *testing.T) {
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
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "layout"), mod); err != nil {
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

	out, code := go2lean("check", "./...")
	if code != 0 {
		t.Fatalf("check ./...: %s", out)
	}
	if !strings.Contains(out, "0 with sorry") || !strings.Contains(out, "checked 6 contracts, 0 without a proof") {
		t.Errorf("check output:\n%s", out)
	}
	for file, wants := range map[string][]string{
		"go-toml/x/x_gen.lean":     {translate.GenHeader, "\nnamespace go_toml.x\n"},
		"yaml.v3/yaml_gen.lean":    {"\nimport «go-toml».x.x_gen\n", "\nnamespace yaml_v3\n", "go_toml.x.Clamp"},
		"yaml.v3/yaml_proofs.lean": {"\nimport «yaml.v3».yaml_gen\nimport «go-toml».x.x_proofs\n", "\nend yaml_v3\n"},
		"a/util/util_gen.lean":     {"\nnamespace a.util\n"},
		"b/util/util_gen.lean":     {"\nnamespace b.util\n"},
		"app/app_gen.lean":         {"\nimport a.util.util_gen\nimport b.util.util_gen\n", "b.util.Dec", "a.util.Inc"},
		"2d/end/end_gen.lean":      {"\nnamespace _2d.end_\n"},
		"2d/end/end_proofs.lean":   {"\nimport «2d».«end».end_gen\n"},
		"lakefile.toml":            {`"«go-toml».x.x_gen",`, `"«yaml.v3».yaml_proofs",`, `"app.app_proofs",`},
	} {
		src := readFile(t, file)
		for _, w := range wants {
			if !strings.Contains(src, w) {
				t.Errorf("%s has no %q:\n%s", file, w, src)
			}
		}
	}

	// check of one package builds its proofs and what they import, and
	// checks the axioms of that package only.
	out, code = go2lean("check", "./a/util")
	if code != 0 || !strings.Contains(out, "checked 1 contracts, 0 without a proof") {
		t.Errorf("check ./a/util = %d:\n%s", code, out)
	}

	// A proof file can import the proofs of the packages that its package
	// imports, but not the proofs of another package.
	proofs := readFile(t, "a/util/util_proofs.lean")
	bad := strings.Replace(proofs, "import a.util.util_gen\n", "import a.util.util_gen\nimport b.util.util_proofs\n", 1)
	if err := writeFile("a/util/util_proofs.lean", bad); err != nil {
		t.Fatal(err)
	}
	out, code = go2lean("gen", "./a/util")
	if code != 1 || !strings.Contains(out, "import b.util.util_proofs: package example.com/layout/a/util does not import package example.com/layout/b/util") {
		t.Errorf("gen with a bad import = %d:\n%s", code, out)
	}
	if err := writeFile("a/util/util_proofs.lean", proofs); err != nil {
		t.Fatal(err)
	}

	// Two packages whose paths map to one Lean namespace: an error that
	// names both.
	if err := writeFile("go_toml/x/x.go", "package x\n\n//lean:ensures result == 1\nfunc One() int { return 1 }\n"); err != nil {
		t.Fatal(err)
	}
	out, code = go2lean("gen", "./go_toml/x")
	if code != 1 || !strings.Contains(out, "the packages example.com/layout/go-toml/x and example.com/layout/go_toml/x both have the Lean namespace go_toml.x") {
		t.Errorf("gen of a package with the namespace of another = %d:\n%s", code, out)
	}
}

// copyDir copies the files in src to dst.
func copyDir(src, dst string) error {
	return filepath.WalkDir(src, func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		rel, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return writeFile(filepath.Join(dst, rel), string(b))
	})
}

// TestCheckListsModels runs go2lean check on testdata/axiomstatus: its axiom
// check lists the havoc and assumption models of the library that the proofs
// reach, from the registry that go2lean embeds (issue #558), and does not fail
// for them.
func TestCheckListsModels(t *testing.T) {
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
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "axiomstatus"), mod); err != nil {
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
	out, code := go2lean("check", "-no-lock", "./...")
	if code != 0 {
		t.Fatalf("check: %s", out)
	}
	for _, w := range []string{
		"the proofs rest on these havoc models",
		"os.Getwd (",
		"the proofs rest on these assumptions about Go",
		"bytes.Buffer.WriteString (",
	} {
		if !strings.Contains(out, w) {
			t.Errorf("check output has no %q:\n%s", w, out)
		}
	}
}
