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

// The rows of the table of issue #300: a function for each, with the contract
// that was locked, and the contract now. The bodies do not matter: the check
// compares the contracts only.
const lockCmpOld = `package m

const Limit = 10

type Celsius int

//lean:requires n > 0
//lean:ensures  result >= 0
func StrongerEnsures(n int) int { return n }

//lean:requires n > 0
//lean:ensures  result >= 0
func WiderRequires(n int) int { return n }

//lean:ensures  result >= 0
func Reworded(n int) int { return n }

//lean:requires n >= 0
//lean:ensures  result >= 0
func NarrowerRequires(n int) int { return n }

//lean:ensures  result >= 0
//lean:ensures  result <= n
func DeletedEnsures(n int) int { return n }

//lean:ensures  result >= 0
func WeakerEnsures(n int) int { return n }

//lean:ensures  result >= 0
func OtherEnsures(n int) int { return n }

//lean:requires n > 5
//lean:ensures  result > 5
func UsesRequires(n int) int { return n + 1 }

//lean:ensures  result <= Limit
func UsesConstant(n int) int { return 0 }

//lean:requires c > 0
//lean:ensures  result > 0
func NamedType(c Celsius) int { return int(c) }

//lean:requires n > 0
//lean:ensures  forall i int :: i >= 0 ==> result >= 0
func Quantified(n int) int { return n }

//lean:requires len(xs) > 0
//lean:ensures  result >= 0
func SliceLen(xs []int) int { return len(xs) }

//lean:ensures  result == a + b
func Pair(a, b int) (result int) { return a + b }

//lean:ensures  result0 >= 0 && result1 >= result0
func Two(n int) (int, int) { return 0, 0 }

//lean:ensures  result >= 0
func Square(n int) int { return n * n }
`

var lockCmpNew = map[string]string{
	// accepted
	"StrongerEnsures": "//lean:requires n > 0\n//lean:ensures  result >= 0 && result <= n\nfunc StrongerEnsures",
	"WiderRequires":   "//lean:requires n >= 0\n//lean:ensures  result >= 0\nfunc WiderRequires",
	"Reworded":        "//lean:ensures  !(result < 0)\nfunc Reworded",
	"UsesRequires":    "//lean:requires n > 0\n//lean:ensures  result > n\nfunc UsesRequires",
	"Quantified":      "//lean:requires n >= 0\n//lean:ensures  forall i int :: i >= 0 ==> result >= 0 && result <= n\nfunc Quantified",
	"SliceLen":        "//lean:requires len(xs) >= 0\n//lean:ensures  result >= 0 && result == len(xs)\nfunc SliceLen",
	"Pair":            "//lean:ensures  result == b + a\nfunc Pair",
	"Two":             "//lean:ensures  result0 >= 0 && result1 >= result0 && result1 <= 5\nfunc Two",
	// rejected
	"NarrowerRequires": "//lean:requires n > 0\n//lean:ensures  result >= 0\nfunc NarrowerRequires",
	"DeletedEnsures":   "//lean:ensures  result >= 0\nfunc DeletedEnsures",
	"WeakerEnsures":    "//lean:ensures  result >= -1\nfunc WeakerEnsures",
	"OtherEnsures":     "//lean:ensures  result <= 5\nfunc OtherEnsures",
	// omega and grind do not prove this one (n * n is not linear)
	"Square":       "//lean:ensures  result == n * n\nfunc Square",
	"UsesConstant": "//lean:ensures  result <= Limit + 100\nfunc UsesConstant",
	"NamedType":    "//lean:requires c >= 0\n//lean:ensures  result > 0\nfunc NamedType",
}

var lockCmpAccepted = []string{"StrongerEnsures", "WiderRequires", "Reworded", "UsesRequires", "Quantified", "SliceLen", "Pair", "Two"}

func TestLockStronger(t *testing.T) {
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
	mod := lockModule(t, lockCmpOld)
	var out bytes.Buffer
	if code := run([]string{"init"}, &out, &out); code != 0 {
		t.Fatalf("init: %s", out.String())
	}
	// Use this copy of the library in place of the one on GitHub.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}
	src := lockCmpOld
	for name, to := range lockCmpNew {
		from := regexp.MustCompile(`(?s)(//lean:[^\n]*\n)+func ` + name).FindString(src)
		if from == "" {
			t.Fatalf("test bug: no %s", name)
		}
		src = strings.Replace(src, from, to, 1)
	}
	if err := writeFile("m.go", src); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	pending, err := checkLock([]string{"./..."}, &stdout, &stderr)
	if err != nil {
		t.Fatalf("checkLock: %v\n%s", err, stderr.String())
	}
	if code := run([]string{"gen", "./..."}, &out, &out); code != 0 {
		t.Fatalf("gen: %s", out.String())
	}
	build := exec.Command("lake", "build", "m_gen")
	build.Dir = mod
	if b, err := build.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, b)
	}
	// The stub proofs of these bodies are not the point.
	if err := os.Remove("m_proofs.lean"); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	failed, err := checkStronger(pending, &stdout, &stderr)
	if err != nil {
		t.Fatalf("checkStronger: %v\n%s", err, stderr.String())
	}
	check := func(failed int, stdout, stderr string, accepted []string) {
		t.Helper()
		for name := range lockCmpNew {
			ok := false
			for _, a := range accepted {
				ok = ok || a == name
			}
			rejected := regexp.MustCompile(`: ` + name + ` differs from the lock, and is not shown`).MatchString(stderr)
			noted := strings.Contains(stdout, "note: "+name+" differs")
			switch {
			case ok && (rejected || !noted):
				t.Errorf("%s should be accepted (rejected %v, noted %v)", name, rejected, noted)
			case !ok && !rejected:
				t.Errorf("%s should be rejected", name)
			}
		}
		if want := len(lockCmpNew) - len(accepted); failed != want {
			t.Errorf("%d changes fail, want %d\n%s", failed, want, stderr)
		}
	}
	check(failed, stdout.String(), stderr.String(), lockCmpAccepted)

	// A proof by hand of an implication that the tactics do not find is
	// used, and checked: a proof with sorry does not count.
	handProof := func(proof string) (int, string, string) {
		t.Helper()
		stub := "import m_gen\nopen Go2Lean Std.WP\nnamespace m\n\ntheorem Square.lock_ensures : ∀ (n : Int64) (res_ : Int64),\n    (True) → (fun result => result.toInt = n.toInt * n.toInt) res_ → (fun result => result.toInt ≥ 0) res_ := by\n" + proof + "\nend m\n"
		if err := writeFile("m_proofs.lean", stub); err != nil {
			t.Fatal(err)
		}
		build := exec.Command("lake", "build", "m_proofs")
		build.Dir = mod
		if b, err := build.CombinedOutput(); err != nil {
			t.Fatalf("lake build m_proofs: %v\n%s", err, b)
		}
		stdout.Reset()
		stderr.Reset()
		failed, err := checkStronger(pending, &stdout, &stderr)
		if err != nil {
			t.Fatalf("checkStronger: %v\n%s", err, stderr.String())
		}
		return failed, stdout.String(), stderr.String()
	}
	f, so, se := handProof("  intro n r _ h\n  have h2 : r.toInt = n.toInt * n.toInt := h\n  show r.toInt ≥ 0\n  rw [h2]\n  rcases Int.le_total 0 n.toInt with h | h\n  · exact Int.mul_nonneg h h\n  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h")
	check(f, so, se, append([]string{"Square"}, lockCmpAccepted...))
	f, so, se = handProof("  sorry")
	check(f, so, se, lockCmpAccepted)
}

// TestLockCheckStronger runs go2lean check on a module whose contract is
// made stronger, and then weaker.
func TestLockCheckStronger(t *testing.T) {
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
	const src = "package m\n\n//lean:requires n >= 0\n//lean:ensures  result >= 0\nfunc F(n int) int { return n }\n"
	lockModule(t, src)
	var out bytes.Buffer
	if code := run([]string{"init"}, &out, &out); code != 0 {
		t.Fatalf("init: %s", out.String())
	}
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}
	check := func(contract string) (int, string, string) {
		t.Helper()
		if err := writeFile("m.go", strings.Replace(src, "//lean:ensures  result >= 0", contract, 1)); err != nil {
			t.Fatal(err)
		}
		var stdout, stderr bytes.Buffer
		code := run([]string{"check", "./..."}, &stdout, &stderr)
		return code, stdout.String(), stderr.String()
	}
	if code, so, se := check("//lean:ensures  result >= 0"); code != 0 {
		t.Fatalf("unchanged: %d\n%s%s", code, so, se)
	}
	code, so, se := check("//lean:ensures  result >= 0 && result == n")
	if code != 0 || !strings.Contains(so, "note: F differs from the lock, and Lean proved that it is at least as strong") {
		t.Errorf("stronger: %d\n%s%s", code, so, se)
	}
	code, so, se = check("//lean:ensures  result >= -1")
	if code != 1 || !strings.Contains(se, "F differs from the lock, and is not shown to be at least as strong") || !strings.Contains(se, "an agent must not") {
		t.Errorf("weaker: %d\n%s%s", code, so, se)
	}
}
