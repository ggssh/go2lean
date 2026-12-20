package main

import (
	"bytes"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRun(t *testing.T) {
	for _, tc := range []struct {
		args []string
		code int
	}{
		{nil, 2},
		{[]string{"version"}, 0},
		{[]string{"help"}, 0},
		{[]string{"gen"}, 2},
		{[]string{"needs"}, 2},
		{[]string{"check", "does-not-exist"}, 1},
		{[]string{"check", "-lib", "x"}, 2},
		{[]string{"nope"}, 2},
	} {
		var out, errOut bytes.Buffer
		if got := run(tc.args, &out, &errOut); got != tc.code {
			t.Errorf("run(%q) = %d, want %d (stderr %q)", tc.args, got, tc.code, errOut.String())
		}
	}
}

func TestInitProject(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	if err := writeFile("go.mod", "module example.com/my-mod\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	if err := writeFile(".gitignore", "/bin"); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"init"}, &out, &out); code != 0 {
		t.Fatalf("init: %d\n%s", code, out.String())
	}
	lake, err := os.ReadFile(filepath.Join(dir, "lakefile.toml"))
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range []string{`name = "my_mod"`, `subDir = "lean"`, `git = "https://github.com/kitproj/go2lean"`, `rev = "main"`, `srcDir = "."`, "\nroots = []\n"} {
		if !strings.Contains(string(lake), s) {
			t.Errorf("lakefile.toml has no %q:\n%s", s, lake)
		}
	}
	if _, err := os.Stat(filepath.Join(dir, "lean-toolchain")); err != nil {
		t.Error(err)
	}
	if b, _ := os.ReadFile(filepath.Join(dir, ".gitignore")); string(b) != "/bin\n.lake/\n" {
		t.Errorf(".gitignore = %q", b)
	}
	// A second init does not change the files.
	out.Reset()
	run([]string{"init"}, &out, &out)
	if !strings.Contains(out.String(), "not changed") || strings.Contains(out.String(), "added") {
		t.Errorf("second init: %s", out.String())
	}
}

// TestOldLayout checks that gen stops with a clear error in a module with a
// Lean project of an older go2lean, in lean/ (issue #110).
func TestOldLayout(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	for name, content := range map[string]string{
		"go.mod":             "module example.com/old\n\ngo 1.24\n",
		"lean/lakefile.toml": "name = \"verify\"\n",
		"p/p.go":             "package p\n\n//lean:ensures result >= 0\nfunc F() int { return 1 }\n",
	} {
		if err := writeFile(name, content); err != nil {
			t.Fatal(err)
		}
	}
	var out, errOut bytes.Buffer
	if code := run([]string{"gen", "./p"}, &out, &errOut); code != 1 {
		t.Fatalf("gen = %d, want 1", code)
	}
	for _, want := range []string{"an older go2lean", "go2lean init", "<dir>/<pkg>_proofs.lean", "init -migrate"} {
		if !strings.Contains(errOut.String(), want) {
			t.Errorf("the error has no %q:\n%s", want, errOut.String())
		}
	}
	if _, err := os.Stat(filepath.Join(dir, "p", "p_gen.lean")); err == nil {
		t.Error("gen wrote a file")
	}
}

// The embedded copies must be the same as the files in lean/.
func TestAssetsUpToDate(t *testing.T) {
	for asset, src := range map[string]string{
		"assets/CheckAxioms.lean": "../../lean/scripts/CheckAxioms.lean",
		"assets/lean-toolchain":   "../../lean/lean-toolchain",
		"../../lean-toolchain":    "../../lean/lean-toolchain",
	} {
		a, err1 := os.ReadFile(asset)
		b, err2 := os.ReadFile(src)
		if err1 != nil || err2 != nil || string(a) != string(b) {
			t.Errorf("%s is not the same as %s; copy it", asset, src)
		}
	}
}

func TestLibraryRev(t *testing.T) {
	defer func(v string) { version = v }(version)
	for v, want := range map[string]string{"dev": "main", "v0.1.0": "v0.1.0"} {
		version = v
		if got := libraryRev(); got != want {
			t.Errorf("version %s: libraryRev() = %s, want %s", v, got, want)
		}
	}
}

func TestDocsURL(t *testing.T) {
	defer func(v string) { version = v }(version)
	version = "v0.7.0"
	want := "https://github.com/kitproj/go2lean/blob/v0.7.0/docs/agents.md"
	if got := docsURL(); got != want {
		t.Errorf("docsURL() = %s, want %s", got, want)
	}
	var out bytes.Buffer
	if code := run([]string{"help"}, &out, io.Discard); code != 0 || !strings.Contains(out.String(), want) {
		t.Errorf("help: code %d, output does not have %s", code, want)
	}
	if _, err := os.Stat(filepath.Join("..", "..", "docs", "agents.md")); err != nil {
		t.Errorf("docs/agents.md, which docsURL names: %v", err)
	}
}
