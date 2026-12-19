package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestMutate runs go2lean mutate (issue #186) on the module in
// testdata/mutate: Max has a contract that kills each mutant that Go tells
// from it, and MaxWeak a contract that the smaller of the two meets too.
func TestMutate(t *testing.T) {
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
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "mutate"), mod); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, string, int) {
		t.Helper()
		var out, errs bytes.Buffer
		code := run(args, &out, &errs)
		return out.String(), errs.String(), code
	}
	if out, errs, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s%s", out, errs)
	}
	// Use this copy of the library in place of the one on GitHub.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}
	src := readFile(t, "pick/pick.go")

	out, errs, code := go2lean("mutate", "-v", "./pick")
	if code != 1 {
		t.Fatalf("mutate: exit code %d, want 1 (a mutant survived)\n%s%s", code, out, errs)
	}
	for _, want := range []string{
		"pick: 2 functions with a proved contract, 10 mutants: 6 killed, 2 survived, 2 probably equivalent; 1 contract weak on purpose (//lean:weak)\n",
		"  not tested, //lean:weak: Half: only the absence of a panic matters\n",
		// The contract of MaxWeak holds for the smaller of a and b.
		"  pick/pick.go:18: the contract of MaxWeak still proves when:\n" +
			"    pick/pick.go:20:2: `if a > b { return a }` is deleted\n" +
			"    pick/pick.go:20:5: `if a > b` becomes `if !(a > b)`\n",
		// Max(a, a) is a with > and with >=.
		"  pick/pick.go:7: the contract of Max still proves, and Go gives the same results, when:\n" +
			"    pick/pick.go:10:7: `a > b` becomes `a >= b`\n",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("mutate: no %q in\n%s", want, out)
		}
	}
	if strings.Contains(out, "the contract of Max still proves when") {
		t.Errorf("mutate: a mutant of Max survived:\n%s", out)
	}
	// The Go file did not change.
	if got := readFile(t, "pick/pick.go"); got != src {
		t.Errorf("mutate changed pick.go:\n%s", got)
	}

	// -run and -json.
	out, errs, code = go2lean("mutate", "-json", "-run", "^Max$", "./pick")
	if code != 0 {
		t.Fatalf("mutate -run ^Max$: exit code %d, want 0\n%s%s", code, out, errs)
	}
	var reports []mutantReport
	if err := json.Unmarshal([]byte(out), &reports); err != nil {
		t.Fatalf("mutate -json: %v\n%s", err, out)
	}
	count := map[string]int{}
	for _, r := range reports {
		if r.Func != "Max" || r.Package != "pick" || r.Contract != "pick/pick.go:7" {
			t.Errorf("mutate -json: %+v", r)
		}
		count[r.Status]++
	}
	if count[mutKilled] != 4 || count[mutEquivalent] != 1 || len(reports) != 5 {
		t.Errorf("mutate -json: %v, want 4 killed and 1 equivalent", count)
	}

	// A proof that fails: mutate does not start.
	proofs := readFile(t, "pick/pick_proofs.lean")
	if err := os.WriteFile("pick/pick_proofs.lean", []byte(strings.Replace(proofs, "go_verify [Max]", "skip", 1)), 0o644); err != nil {
		t.Fatal(err)
	}
	if out, errs, code := go2lean("mutate", "./pick"); code != 1 || !strings.Contains(errs, "the proofs must pass before go2lean mutate") {
		t.Errorf("mutate with a proof that fails: exit code %d\n%s%s", code, out, errs)
	}
}
