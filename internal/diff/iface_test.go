package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// Assertions and cases of an interface on an any, and named types of a
// function (issue #61). The harness gives each function with an any
// parameter a value of each case of GoAny: nil, the basic types, the
// structs and the named types of the package, and errors. Go and the model
// must agree on which of them implement each interface, on the panic of an
// assertion that fails, and on the panic of a call of a nil function.
const ifaceSrc = `package ifacediff

import (
	"errors"
	"fmt"
)

type Shape interface{ Area() int }

type Sq struct{ S int }

func (s Sq) Area() int { return s.S * 2 }

type Rect struct{ W, H int }

func (r Rect) Area() int { return r.W + r.H }

func (r Rect) String() string { return "rect" }

type Pt struct{ X int }

func (p *Pt) String() string { return "pt" }

type Name string

func (n Name) String() string { return string(n) }

type CodeErr struct{ C int }

func (e CodeErr) Error() string { return "codeerr" }

func AreaOf(x any) int {
	if s, ok := x.(Shape); ok {
		return s.Area()
	}
	return -1
}

func MustArea(x any) int { return x.(Shape).Area() }

func Kind(x any) int {
	switch v := x.(type) {
	case nil:
		return 0
	case Shape:
		return 10 + v.Area()
	case fmt.Stringer:
		return 2
	case error:
		return 3
	}
	return 4
}

func IsStringer(x any) bool {
	_, ok := x.(fmt.Stringer)
	return ok
}

func HasArea(x any) bool {
	_, ok := x.(interface{ Area() int })
	return ok
}

func IsErrorLike(x any) bool {
	_, ok := x.(interface{ Error() string })
	return ok
}

func Both(x any) int {
	switch x.(type) {
	case fmt.Stringer, Shape:
		return 1
	case error:
		return 2
	}
	return 0
}

// mk has a function parameter, so the harness does not call it: fmt would
// print a Rect with its String method.
func mk(i int, _ func()) any {
	switch i {
	case 0:
		return Sq{S: 2}
	case 1:
		return Rect{W: 2, H: 3}
	case 2:
		return Name("a")
	case 3:
		return errors.New("e")
	case 4:
		return Pt{}
	case 6:
		return CodeErr{C: 1}
	case 7:
		return fmt.Errorf("w: %w", errors.New("e"))
	}
	return nil
}

func KindOf(i uint8) int { return Kind(mk(int(i%8), nil)) }

func StringerOf(i uint8) bool { return IsStringer(mk(int(i%8), nil)) }

func ErrorLikeOf(i uint8) bool { return IsErrorLike(mk(int(i%8), nil)) }

func MustAreaOf(i uint8) int { return MustArea(mk(int(i%8), nil)) }

type Op func(int) int

func (o Op) Apply(x int) int { return o(x) }

func (o Op) Twice(x int) int { return o(o(x)) }

func double(x int) int { return x * 2 }

func pick(i int) Op {
	switch i {
	case 0:
		return double
	case 1:
		return Op(func(x int) int { return x + 1 })
	case 2:
		return nil
	}
	var o Op
	return o
}

func RunOp(i uint8, x int8) int {
	o := pick(int(i % 4))
	return o.Apply(int(x)) + o.Twice(1)
}

func Apply(i uint8, x int8) int { return pick(int(i % 4))(int(x)) }
`

// TestIfaceAssertions is the differential test of the assertions to an
// interface on an any and of the named types of a function (issue #61).
func TestIfaceAssertions(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	files := map[string]string{
		"go.mod":   "module ifacediff\n\ngo 1.24\n",
		"iface.go": ifaceSrc,
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"AreaOf", "Kind", "IsStringer", "HasArea", "IsErrorLike", "Both", "MustArea", "KindOf", "StringerOf", "ErrorLikeOf", "MustAreaOf", "RunOp", "Apply"} {
		if slices.Contains(rep.Skipped, fn) {
			t.Errorf("%s is skipped", fn)
		}
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls", rep.Calls)
}
