package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const lockBase = `package m

// F is the contract.
//
//lean:requires n >= 0
//lean:ensures  result >= 0
func F(n int) int {
	//lean:invariant true
	for i := 0; i < n; i++ {
	}
	return n
}

// T is trusted.
//
//lean:trusted
//lean:ensures result >= 0
func T(n int) int { return n }

// G has no contract.
func G() {}
`

// lockModule makes a module in a directory, and locks it.
func lockModule(t *testing.T, src string) string {
	t.Helper()
	dir := t.TempDir()
	t.Chdir(dir)
	if err := writeFile("go.mod", "module example.com/m\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	if err := writeFile("m.go", src); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"lock", "./..."}, &out, &out); code != 0 {
		t.Fatalf("lock: %d\n%s", code, out.String())
	}
	return dir
}

// problems compares the code of src with the lock of the module.
func problems(t *testing.T, src string) (fails, notes []string) {
	t.Helper()
	fails, notes, _ = problemsPending(t, src)
	return fails, notes
}

// problemsPending is problems, and the changes that check leaves to Lean:
// the requires and ensures lines that are not the same, and not plainly
// stronger.
func problemsPending(t *testing.T, src string) (fails, notes []string, pending []*lockCmp) {
	t.Helper()
	if err := writeFile("m.go", src); err != nil {
		t.Fatal(err)
	}
	mods, err := scanModules([]string{"./..."})
	if err != nil {
		t.Fatal(err)
	}
	lock, err := readLock(filepath.Join(mods[0].root, lockFile))
	if err != nil {
		t.Fatal(err)
	}
	return lockProblems(lock, mods[0].entries, mods[0].scanned)
}

func TestLockFile(t *testing.T) {
	dir := lockModule(t, lockBase)
	b, err := os.ReadFile(filepath.Join(dir, lockFile))
	if err != nil {
		t.Fatal(err)
	}
	got := string(b)
	for _, want := range []string{
		"func . F\n\tsig func F(n int) int\n\trequires n >= 0\n\tensures result >= 0\n",
		"func . T\n\tsig func T(n int) int\n\ttrusted\n\tensures result >= 0\n\tbody sha256:",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("lock file lacks %q:\n%s", want, got)
		}
	}
	if strings.Contains(got, "invariant") || strings.Contains(got, " G\n") {
		t.Errorf("lock file has an invariant or a function with no contract:\n%s", got)
	}
	if f, n := problems(t, lockBase); len(f)+len(n) != 0 {
		t.Errorf("unchanged code: %v %v", f, n)
	}
}

func TestLockChanges(t *testing.T) {
	for _, tc := range []struct {
		name     string
		from, to string
		fail     string // a part of the failure; "" if none
		note     string // a part of the note; "" if none
		pending  bool   // check leaves it to Lean (see lockcmp.go)
	}{
		{"changed", "//lean:ensures  result >= 0", "//lean:ensures  true", "", "", true},
		{"reworded spaces", "//lean:ensures  result >= 0", "//lean:ensures result  >=  0", "", "", false},
		{"removed requires", "//lean:requires n >= 0\n", "", "", "at least as strong", false},
		{"removed ensures", "//lean:ensures  result >= 0\n", "", "", "", true},
		{"added ensures", "//lean:ensures  result >= 0", "//lean:ensures  result >= 0\n//lean:ensures  result <= n", "", "at least as strong", false},
		{"added requires", "//lean:requires n >= 0", "//lean:requires n >= 0\n//lean:requires n < 100", "", "", true},
		{"always changed", "//lean:requires n >= 0", "//lean:always true\n//lean:requires n >= 0", "the line //lean:always true is new", "", false},
		{"removed function", "func F(n int) int {", "func F2(n int) int {", "the contract of F is removed", "F2 has a contract", false},
		{"removed contract", "//lean:requires n >= 0\n//lean:ensures  result >= 0\nfunc F", "func F", "the contract of F is removed", "", false},
		{"trusted", "//lean:ensures  result >= 0\nfunc F", "//lean:trusted\n//lean:ensures  result >= 0\nfunc F", "it is now //lean:trusted", "", false},
		{"may_panic", "//lean:ensures  result >= 0\nfunc F", "//lean:may_panic\n//lean:ensures  result >= 0\nfunc F", "it is now //lean:may_panic", "", false},
		{"trusted body", "func T(n int) int { return n }", "func T(n int) int { return 0 }", "the body of a //lean:trusted function changed", "", false},
		{"trusted body formatting", "func T(n int) int { return n }", "func T(n int) int {\n\t// a comment\n\treturn n\n}", "", "", false},
		{"signature", "func F(n int) int {", "func F(n int64) int {", "the signature changed", "", false},
		{"new contract", "// G has no contract.\nfunc G() {}", "// G has one.\n//\n//lean:ensures true\nfunc G() {}", "", "G has a contract", false},
		{"new function", "func G() {}", "//lean:ensures true\nfunc H() {}", "", "H has a contract", false},
		{"invariant only", "//lean:invariant true", "//lean:invariant false\n\t//lean:decreases n", "", "", false},
		{"reordered", "//lean:requires n >= 0\n//lean:ensures  result >= 0", "//lean:ensures  result >= 0\n//lean:requires n >= 0", "", "", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			lockModule(t, lockBase)
			if !strings.Contains(lockBase, tc.from) {
				t.Fatalf("test bug: %q is not in the source", tc.from)
			}
			fails, notes, pend := problemsPending(t, strings.Replace(lockBase, tc.from, tc.to, 1))
			check := func(kind string, got []string, want string) {
				joined := strings.Join(got, "\n")
				if want == "" && len(got) > 0 || want != "" && !strings.Contains(joined, want) {
					t.Errorf("%s: got %q, want %q", kind, joined, want)
				}
			}
			check("failures", fails, tc.fail)
			check("notes", notes, tc.note)
			if (len(pend) > 0) != tc.pending {
				t.Errorf("pending: got %d, want pending %v", len(pend), tc.pending)
			}
		})
	}
}

func TestLockCheckFails(t *testing.T) {
	lockModule(t, lockBase)
	if err := writeFile("m.go", strings.Replace(lockBase, "//lean:ensures  result >= 0\nfunc F", "//lean:may_panic\n//lean:ensures  result >= 0\nfunc F", 1)); err != nil {
		t.Fatal(err)
	}
	var out, errOut bytes.Buffer
	if code := run([]string{"check", "./..."}, &out, &errOut); code != 1 {
		t.Fatalf("check: %d, want 1\n%s%s", code, out.String(), errOut.String())
	}
	if s := errOut.String(); !strings.Contains(s, "m.go:") || !strings.Contains(s, "differs from the lock") || !strings.Contains(s, "an agent must not") {
		t.Errorf("stderr: %s", s)
	}
	// Locking again accepts the change.
	if code := run([]string{"lock", "./..."}, &out, &errOut); code != 0 {
		t.Fatalf("lock: %d\n%s", code, errOut.String())
	}
	if f, _ := problems(t, strings.Replace(lockBase, "//lean:ensures  result >= 0\nfunc F", "//lean:may_panic\n//lean:ensures  result >= 0\nfunc F", 1)); len(f) != 0 {
		t.Errorf("after lock: %v", f)
	}
}

func TestLockMissingAndRemovedPackage(t *testing.T) {
	dir := lockModule(t, lockBase)
	if err := writeFile("sub/sub.go", "package sub\n\n//lean:ensures true\nfunc S() {}\n"); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run([]string{"lock", "./..."}, &out, &out); code != 0 {
		t.Fatal(out.String())
	}
	// A lock of one package keeps the entries of the others.
	if code := run([]string{"lock", "./sub"}, &out, &out); code != 0 {
		t.Fatal(out.String())
	}
	b, _ := os.ReadFile(filepath.Join(dir, lockFile))
	if !strings.Contains(string(b), "func . F\n") || !strings.Contains(string(b), "func sub S\n") {
		t.Errorf("lock file:\n%s", b)
	}
	// A package that is gone fails, whichever packages check looks at.
	if err := os.RemoveAll("sub"); err != nil {
		t.Fatal(err)
	}
	mods, err := scanModules([]string{"."})
	if err != nil {
		t.Fatal(err)
	}
	lock, _ := readLock(filepath.Join(dir, lockFile))
	if fails, _, _ := lockProblems(lock, mods[0].entries, mods[0].scanned); len(fails) != 1 || !strings.Contains(fails[0], "sub.S is removed") {
		t.Errorf("failures: %v", fails)
	}
}

func TestReadLockErrors(t *testing.T) {
	dir := t.TempDir()
	for name, content := range map[string]string{
		"nover": "func . F\n\tsig func F()\n",
		"newer": "lock 2\n",
		"junk":  "lock 1\nhello\n",
	} {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, err := readLock(p); err == nil {
			t.Errorf("%s: no error", name)
		}
	}
}
