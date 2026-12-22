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

// TestLoopReturnNames builds the model of functions that return early from a
// loop (issues #736 and #739): a negative literal, and other values that are
// not atoms, after `ret := some`, and locals, parameters and range variables
// that are named like a name the generator itself uses (v, ret, r, acc, x, s,
// i, n, e, ok, done, ...). The model must compile, and run-diff must find no
// difference with Go.
func TestLoopReturnNames(t *testing.T) {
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
	if err := writeFile(filepath.Join(mod, "go.mod"), "module example.com/lr\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	src := `package p

//lean:ensures result >= -1 && result <= 1
func Sign(xs []int) int {
	for _, x := range xs {
		if x < 0 {
			return -1
		}
	}
	return 0
}

//lean:ensures true
func NegPair(xs []int) (int, int) {
	for i, x := range xs {
		if x < 0 {
			return -1, -i
		}
	}
	return 0, -2
}

//lean:ensures true
func NegFloat(xs []float64) float64 {
	for _, x := range xs {
		if x < 0 {
			return -1.5
		}
	}
	return 0
}

//lean:ensures true
func NegExpr(xs []int) int {
	for _, x := range xs {
		if x < 0 {
			return -x
		}
	}
	return 0
}

//lean:ensures true
func NotBool(xs []int) bool {
	for _, x := range xs {
		if x < 0 {
			return !(x == -1)
		}
	}
	return false
}

//lean:ensures true
func NegClosure(xs []int) int {
	f := func() int {
		for _, x := range xs {
			if x < 0 {
				return -1
			}
		}
		return 0
	}
	return f()
}

//lean:ensures true
func V(in []int) ([]int, bool) {
	v := []int{}
	for _, x := range in {
		if x < 0 {
			return nil, false
		}
		v = append(v, x)
	}
	return v, true
}

//lean:ensures true
func Names(in []int) (int, bool) {
	v, ret, r, acc, s, i, n, e, ok, done, res, a, b := 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
	for _, x := range in {
		if x < 0 {
			return v + ret + r + acc + s + i + n + e + ok + done + res + a + b, false
		}
		acc += x
		s++
		v = x
		i = n
	}
	return acc, true
}

//lean:ensures true
func ShadowInLoop(in []int) int {
	for _, v := range in {
		for i := range v {
			s := i
			if s > 3 {
				return s
			}
		}
	}
	return -1
}

//lean:ensures true
func Closure(in []int) int {
	v := 0
	f := func() int {
		for _, x := range in {
			if x < 0 {
				return v + x
			}
		}
		return -1
	}
	return f()
}

//lean:ensures true
func Ptr(in []*int) *int {
	var v *int
	for _, x := range in {
		if x != nil {
			return x
		}
		v = x
	}
	return v
}

//lean:ensures true
func Opt(in []error) error {
	var v error
	for _, x := range in {
		if x != nil {
			return x
		}
	}
	return v
}

func id(x int) int { return x }

type pt struct{ a, b int }

//lean:ensures true
func NegShapes(xs []int) (int, []int, pt, [2]int, bool, uint8) {
	for _, x := range xs {
		if x < 0 {
			if x < -10 {
				return id(-1), []int{-1, -2}, pt{-1, -x}, [2]int{-3, 4}, x == -1, 0
			}
			return -x + -1, []int{-x}, pt{a: -1}, [2]int{}, -x > -1, 1
		}
	}
	return -1, nil, pt{}, [2]int{}, false, 2
}

//lean:ensures true
func NegMap(xs []int) map[int]int {
	for _, x := range xs {
		if x < 0 {
			return map[int]int{-1: -1}
		}
	}
	return nil
}

//lean:ensures true
func Assert(xs []any) (int, bool) {
	v := 0
	for _, x := range xs {
		if n, ok := x.(int); ok {
			v += n
		}
		if s, ok := x.(string); ok && s == "" {
			return -1, false
		}
		if e, ok := x.(error); ok && e != nil {
			return v, false
		}
	}
	return v, true
}

//lean:ensures true
func PtrV(xs []*pt) int {
	v := 0
	for _, p := range xs {
		if p == nil {
			return -1
		}
		v += p.a
	}
	return v
}

//lean:ensures true
func Assert1(x any) int {
	v := 1
	n := x.(int)
	v += n
	v++
	return v
}

//lean:ensures true
func Str(in []string) (string, error) {
	v := ""
	for _, x := range in {
		if x == "" {
			return "", nil
		}
		v += x
	}
	return v, nil
}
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
	out, code := go2lean("check", "-no-lock", "./p")
	if strings.Contains(out, "does not compile") {
		t.Errorf("check: the model does not compile (code %d):\n%s", code, out)
	}
	out, code = go2lean("run-diff", "./p")
	if code != 0 || !strings.Contains(out, "0 with different results") {
		t.Errorf("run-diff = %d:\n%s", code, out)
	}
}
