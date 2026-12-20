package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestRevOf(t *testing.T) {
	for in, want := range map[string]string{
		"v0.13.0": "v0.13.0",
		"dev":     "main",
		"":        "main",
		// A pseudo-version is not a tag: lake needs the commit (issue #359).
		"v0.0.0-20261219225627-6454aa1574e9":       "main",
		"v0.0.0-20261219225627-6454aa1574e9+dirty": "main",
		"v0.13.1-0.20261219225627-6454aa1574e9":    "main",
		"v1.2.3-pre.0.20261219225627-6454aa1574e9": "main",
		"v0.13.0-rc.1":         "v0.13.0-rc.1",
		"v0.13.0+incompatible": "v0.13.0+incompatible",
	} {
		if got := revOf(in); got != want {
			t.Errorf("revOf(%q) = %q, want %q", in, got, want)
		}
	}
}

func TestCommitRev(t *testing.T) {
	full := "6454aa1574e9" + strings.Repeat("0", 28)
	for _, c := range []struct{ short, full, want string }{
		{"6454aa1574e9", full, full},                         // lake accepts the 40-character hash
		{"6454aa1574e9", "", "main"},                         // not built in a clone: no full hash
		{"6454aa1574e9", "ffffffffffff" + full[12:], "main"}, // another commit
	} {
		if got := commitRev(c.short, c.full); got != c.want {
			t.Errorf("commitRev(%q, %q) = %q, want %q", c.short, c.full, got, c.want)
		}
	}
}

const oldProofSrc = `/-
Proofs of the contracts in Abs.
-/
import Verify.Gen.Abs
import Verify.Proofs.Util

open Go2Lean Std.WP

namespace Verify.Abs

theorem F.correct : True := by
  have := Verify.Util.helper
  have := Verify.Gen.Util.x
  trivial

end Verify.Abs
`

func oldLayoutModule(t *testing.T) string {
	dir := t.TempDir()
	t.Chdir(dir)
	for name, content := range map[string]string{
		"go.mod":                        "module example.com/old\n\ngo 1.24\n",
		"lean/lakefile.toml":            "name = \"verify\"\n",
		"lean/Verify/Gen/Abs.lean":      "-- generated\n",
		"lean/Verify/Proofs/Abs.lean":   oldProofSrc,
		"lean/Verify/Proofs/Util.lean":  "import Verify.Gen.Util\nnamespace Verify.Util\nend Verify.Util\n",
		"lean/Verify/Proofs/Ghost.lean": "namespace Verify.Ghost\nend Verify.Ghost\n",
		"abs/abs.go":                    "package abs\n\nimport \"example.com/old/internal/util\"\n\n//lean:ensures result >= 0\nfunc F() int { return util.G() }\n",
		"internal/util/util.go":         "package util\n\n//lean:ensures result >= 0\nfunc G() int { return 1 }\n",
	} {
		if err := writeFile(name, content); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// TestInitMigrate checks that init -migrate moves the proofs of the old
// layout, rewrites their names, overwrites and removes nothing, and that gen
// then keeps the moved proofs (issue #359).
func TestInitMigrate(t *testing.T) {
	dir := oldLayoutModule(t)
	var out bytes.Buffer
	if code := run([]string{"init", "-migrate"}, &out, &out); code != 0 {
		t.Fatalf("init -migrate: %d\n%s", code, out.String())
	}
	got := readFile(t, filepath.Join(dir, "abs", "abs_proofs.lean"))
	for _, want := range []string{"import abs.abs_gen\n", "import internal.util.util_proofs\n", "namespace abs\n", "end abs\n",
		"have := internal.util.helper", "have := internal.util.util_gen.x"} {
		if !strings.Contains(got, want) {
			t.Errorf("abs_proofs.lean has no %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "Verify.Abs") || strings.Contains(got, "Verify.Gen") {
		t.Errorf("abs_proofs.lean has an old name:\n%s", got)
	}
	if _, err := os.Stat(filepath.Join(dir, "internal", "util", "util_proofs.lean")); err != nil {
		t.Error(err)
	}
	// Nothing is removed.
	if b := readFile(t, filepath.Join(dir, "lean", "Verify", "Proofs", "Abs.lean")); b != oldProofSrc {
		t.Errorf("the old file changed:\n%s", b)
	}
	for _, want := range []string{"Ghost.lean: not migrated: no package", "2 proof file(s) moved, 1 left"} {
		if !strings.Contains(out.String(), want) {
			t.Errorf("output has no %q:\n%s", want, out.String())
		}
	}
	// A second run changes nothing, and says why.
	out.Reset()
	if code := run([]string{"init", "-migrate"}, &out, &out); code != 0 {
		t.Fatalf("second init -migrate: %d\n%s", code, out.String())
	}
	if !strings.Contains(out.String(), "abs_proofs.lean is there already") || !strings.Contains(out.String(), "0 proof file(s) moved, 3 left") {
		t.Errorf("second run:\n%s", out.String())
	}
	if readFile(t, filepath.Join(dir, "abs", "abs_proofs.lean")) != got {
		t.Error("the second run changed the proof file")
	}
	// gen keeps the proofs that were moved.
	out.Reset()
	if code := run([]string{"gen", "./abs"}, &out, &out); code != 0 {
		t.Fatalf("gen: %d\n%s", code, out.String())
	}
	after := readFile(t, filepath.Join(dir, "abs", "abs_proofs.lean"))
	if !strings.Contains(after, "have := internal.util.helper") || !strings.Contains(after, "theorem F.correct : True") {
		t.Errorf("gen lost the proofs:\n%s", after)
	}
}

// TestInitMigrateStubs checks that a proof file that gen made is not
// overwritten, and is reported.
func TestInitMigrateStubs(t *testing.T) {
	dir := oldLayoutModule(t)
	if err := writeFile("abs/abs_proofs.lean", "-- stub\n"); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"init", "-migrate"}, &out, &out); code != 0 {
		t.Fatalf("init -migrate: %d\n%s", code, out.String())
	}
	if readFile(t, filepath.Join(dir, "abs", "abs_proofs.lean")) != "-- stub\n" {
		t.Error("the proof file was overwritten")
	}
	if !strings.Contains(out.String(), "abs_proofs.lean is there already") {
		t.Errorf("output:\n%s", out.String())
	}
}

// TestInitMigrateAmbiguous checks that a name that two packages have moves
// no file.
func TestInitMigrateAmbiguous(t *testing.T) {
	dir := oldLayoutModule(t)
	if err := writeFile("other/abs/abs.go", "package abs\n\n//lean:ensures result >= 0\nfunc H() int { return 1 }\n"); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"init", "-migrate"}, &out, &out); code != 0 {
		t.Fatalf("init -migrate: %d\n%s", code, out.String())
	}
	if _, err := os.Stat(filepath.Join(dir, "abs", "abs_proofs.lean")); err == nil {
		t.Error("an ambiguous file was moved")
	}
	if !strings.Contains(out.String(), "more than one package (example.com/old/abs, example.com/old/other/abs)") {
		t.Errorf("output:\n%s", out.String())
	}
}

func TestInitMigrateNothing(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	if err := writeFile("go.mod", "module example.com/new\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"init", "-migrate"}, &out, &out); code != 1 || !strings.Contains(out.String(), "nothing to migrate") {
		t.Errorf("code %d:\n%s", code, out.String())
	}
}
