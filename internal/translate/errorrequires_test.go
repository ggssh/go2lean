package translate

import (
	"strings"
	"testing"
)

// An error type whose Error and Unwrap methods have no precondition, or only
// that a pointer receiver is not nil, still translates (issue #657 rejects
// the other preconditions: testdata/errorrequiresreject).
func TestErrorMethodRequiresPermitted(t *testing.T) {
	src := `package p

type V struct {
	N   int
	Err error
}

//lean:ensures result == "v"
func (v V) Error() string { return "v" }

func (v V) Unwrap() error { return v.Err }

type P struct{ Err error }

//lean:requires p != nil
func (p *P) Error() string { return "p" }

//lean:requires nil != p
func (p *P) Unwrap() error { return p.Err }

//lean:ensures true
func A() error { return V{N: 1} }

//lean:ensures true
func B() error { return &P{Err: V{}} }
`
	out, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"instance : ErrType V", "instance : ErrType P"} {
		if !strings.Contains(out.Gen, want) {
			t.Errorf("no %q in:\n%s", want, out.Gen)
		}
	}
}

// A package that declares nil hides the predeclared nil: p != nil is then a
// precondition that the instance does not hold.
func TestErrorMethodRequiresShadowedNil(t *testing.T) {
	src := `package p

var nil = 0

type P struct{ N int }

//lean:requires p != nil
func (p *P) Error() string { return "p" }

//lean:ensures true
func B() error { return &P{} }
`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "issue #657") {
		t.Fatalf("want a rejection (issue #657), got %v", err)
	}
}
