package diff

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestUntakenInputBranches reproduces the panic and return mismatch from
// #673 with the lt-as-le test defect. An environment or clock read on an
// untaken branch must not hide the mismatch.
func TestUntakenInputBranches(t *testing.T) {
	lib, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	root := filepath.Dir(lib)
	mod := newUntakenInputModule(t, `package untaken

import (
	"os"
	"time"
)

func C(n int) int {
	if n < n {
		panic("comparison must fail")
	}
	return n + 2
}

func CE(n int) int {
	if n == 123456789 {
		return len(os.Getenv("HOME"))
	}
	return C(n)
}

func CT(n int) int {
	if n == 123456789 {
		return int(time.Now().Unix())
	}
	return C(n)
}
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
			if r.Calls != 3*cases || len(r.Skipped) != 0 || len(r.Unknown) != 0 {
				t.Errorf("%d calls, skipped %v, model unknown %+v", r.Calls, r.Skipped, r.Unknown)
			}
			byFunc := map[string]int{}
			for _, m := range r.Mismatches {
				fn, arg, _ := strings.Cut(strings.TrimSuffix(m.Call, ")"), "(")
				n, err := strconv.ParseInt(arg, 10, 64)
				if err != nil || n == 123456789 || m.Go != strconv.FormatInt(n+2, 10) || m.Lean != "panic" {
					t.Errorf("unexpected mismatch %+v", m)
				}
				byFunc[fn]++
			}
			for _, fn := range []string{"C", "CE", "CT"} {
				if byFunc[fn] != cases {
					t.Errorf("%s had %d mismatches, want %d", fn, byFunc[fn], cases)
				}
			}
		})
	}
}

// The first call reads the clock. The second has the same arguments but
// skips the read because the first call changed the package state.
func TestUntakenInputBranchAfterStateChange(t *testing.T) {
	lean := needLean(t)
	mod := newUntakenInputModule(t, `package untaken

import "time"

var readClock = true

func C() int {
	if readClock {
		readClock = false
		return int(time.Now().Unix())
	}
	n := 0
	if n < n {
		panic("comparison must fail")
	}
	return 2
}
`)
	r, err := Run(mod, Options{LeanDir: lean, Cases: 2, Seed: 1, Defect: "lt-as-le"})
	if err != nil {
		t.Fatal(err)
	}
	if r.Calls != 2 || len(r.Unknown) != 1 || len(r.Mismatches) != 1 {
		t.Fatalf("%d calls, mismatches %+v, model unknown %+v", r.Calls, r.Mismatches, r.Unknown)
	}
	if u := r.Unknown[0]; len(u.Placeholders) != 1 || u.Placeholders[0] != "nowTime" || u.Lean == "panic" {
		t.Errorf("first call: model unknown %+v, want a clock result", u)
	}
	if m := r.Mismatches[0]; m != (Mismatch{Call: "C()", Go: "2", Lean: "panic"}) {
		t.Errorf("second call: unexpected mismatch %+v", m)
	}
}

func newUntakenInputModule(t *testing.T, src string) string {
	t.Helper()
	mod := t.TempDir()
	for name, contents := range map[string]string{
		"go.mod":   "module example.com/untaken\n\ngo 1.24\n",
		"input.go": src,
	} {
		if err := os.WriteFile(filepath.Join(mod, name), []byte(contents), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return mod
}
