package diff

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestUntakenArgumentFreeStandIn is the rest of #660 in the compiled model: a
// stand-in that ignores its arguments (parseFloatValue, erfValue) was a
// closed term, computed when the program starts, so run-diff looked it up
// statically and a call that skipped strconv.ParseFloat or math.Erf, and
// differed, was "model unknown". With placeholderOn it is printed at each
// call that reaches it: a call that skips it differs, one that reaches it is
// unknown. Before the fix, CF and CE were model unknown (parseFloatValue,
// erfValue) in both layouts.
func TestUntakenArgumentFreeStandIn(t *testing.T) {
	lib, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	root := filepath.Dir(lib)
	mod := newUntakenInputModule(t, `package untaken

import (
	"math"
	"strconv"
)

// With the defect lt-as-le the model returns 1, Go 2: a wrong value, not
// a panic (a panic on one side is always a difference).
func C(n int) int {
	if n < n {
		return 1
	}
	return 2
}

func CF(n int) int {
	if n == 123456789 {
		v, _ := strconv.ParseFloat("1.5", 64)
		return int(v)
	}
	return C(n)
}

func CE(n int) int {
	if n == 123456789 {
		return int(math.Erf(0.5))
	}
	return C(n)
}

// Reached: the stand-in is printed for each call.
func R(x float64) float64 { return math.Erf(x) }

// Reached with a literal argument: a closed term in the model, which the
// harness must not compute once for all the calls.
func K(n int) float64 { return math.Erf(0.5) + float64(n-n) }

// The parameter is not used: the compiled model is computed once for all
// the calls, and prints erfValue at the first call only (review of #720).
func K2(n int) float64 { return math.Erf(0.5) }

type T struct{ X int }

// The receiver and the parameter are not used.
func (t T) M(n int) float64 { return math.Erf(0.5) }
`)
	toolchain, err := os.ReadFile(filepath.Join(root, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	files := map[string]string{
		"lakefile.toml":  fmt.Sprintf("name = \"untaken\"\n\n[[require]]\nname = \"go2lean\"\npath = %q\n", filepath.ToSlash(lib)),
		"lean-toolchain": string(toolchain),
	}
	for name, contents := range files {
		if err := os.WriteFile(filepath.Join(mod, name), []byte(contents), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, tc := range []struct{ name, leanDir string }{
		{"root", root},
		{"downstream", mod},
	} {
		t.Run(tc.name, func(t *testing.T) {
			const cases = 4
			r, err := Run(mod, Options{LeanDir: tc.leanDir, Cases: cases, Seed: 1, Defect: "lt-as-le"})
			if err != nil {
				t.Fatal(err)
			}
			byFunc := map[string]int{}
			for _, m := range r.Mismatches {
				fn, _, _ := strings.Cut(m.Call, "(")
				if m.Go != "2" || m.Lean != "1" {
					t.Errorf("unexpected mismatch %+v", m)
				}
				byFunc[fn]++
			}
			for _, fn := range []string{"C", "CF", "CE"} {
				if byFunc[fn] != cases {
					t.Errorf("%s had %d mismatches, want %d", fn, byFunc[fn], cases)
				}
			}
			unknown := 0
			for _, u := range r.Unknown {
				if !(strings.HasPrefix(u.Call, "R(") || strings.HasPrefix(u.Call, "K(") || strings.HasPrefix(u.Call, "K2(") || strings.HasPrefix(u.Call, "T.M(")) || len(u.Placeholders) != 1 || u.Placeholders[0] != "erfValue" {
					t.Errorf("unexpected model unknown %+v", u)
				}
				unknown++
			}
			if unknown != 4*cases {
				t.Errorf("R, K, K2 and T.M: %d calls model unknown, want %d (erfValue printed at each call)", unknown, 4*cases)
			}
		})
	}
}

func TestNoClosedTermsBeforeNamespace(t *testing.T) {
	got, err := noClosedTerms("import Go2Lean\nopen Go2Lean Std.WP\n\nnamespace p\n\ndef F : Nat := 1\n")
	if err != nil {
		t.Fatal(err)
	}
	want := "import Go2Lean\nopen Go2Lean Std.WP\n\nset_option compiler.extract_closed false\n\nnamespace p\n\ndef F : Nat := 1\n"
	if got != want {
		t.Errorf("got %q, want %q", got, want)
	}
	if _, err := noClosedTerms("import Go2Lean\ndef F : Nat := 1\n"); err == nil {
		t.Error("a model with no namespace: no error")
	}
}

// A parameter whose Lean name is escaped («ñ») is a use of the parameter
// (ignoresParams): the calls of U do not share the placeholders of the
// first one, so the wrong values of its even calls stay differences (review
// of #720).
func TestEscapedParamIsUsed(t *testing.T) {
	lib, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	mod := newUntakenInputModule(t, `package untaken

import (
	"fmt"
	"strconv"
)

func C(n int) int {
	if n < n {
		return 1
	}
	return 2
}

func U(ñ int) string {
	if ñ%2 != 0 {
		return fmt.Sprintf("%x", ñ)
	}
	return strconv.Itoa(C(ñ))
}
`)
	toolchain, err := os.ReadFile(filepath.Join(filepath.Dir(lib), "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	for name, contents := range map[string]string{
		"lakefile.toml":  fmt.Sprintf("name = \"untaken\"\n\n[[require]]\nname = \"go2lean\"\npath = %q\n", filepath.ToSlash(lib)),
		"lean-toolchain": string(toolchain),
	} {
		if err := os.WriteFile(filepath.Join(mod, name), []byte(contents), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	r, err := Run(mod, Options{LeanDir: mod, Cases: 8, Seed: 1, Defect: "lt-as-le"})
	if err != nil {
		t.Fatal(err)
	}
	odd, even := 0, 0
	for _, u := range r.Unknown {
		if !strings.HasPrefix(u.Call, "U(") {
			t.Errorf("unexpected model unknown %+v", u)
		}
		odd++
	}
	for _, m := range r.Mismatches {
		if strings.HasPrefix(m.Call, "U(") {
			if m.Go != `"2"` && m.Go != "2" {
				t.Errorf("unexpected mismatch %+v", m)
			}
			even++
		}
	}
	if odd == 0 || even == 0 {
		t.Errorf("U: %d calls model unknown (odd), %d differences (even); want both", odd, even)
	}
	if odd+even != 8 {
		t.Errorf("U: %d of 8 calls are unknown or differ", odd+even)
	}
}
