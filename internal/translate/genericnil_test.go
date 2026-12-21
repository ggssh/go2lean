package translate

import (
	"strings"
	"testing"
)

// A nil argument for a parameter of a generic type ([]T) has the type of the
// instance, not []T: T is not in scope in the caller (issue #392).
func TestGenericNilArgument(t *testing.T) {
	const src = `package p
type Rec struct{ N int }
func First[T any](s []T) T { var z T; if len(s) == 0 { return z }; return s[0] }
func Use() Rec { return First[Rec](nil) }
func Count[T any](s []T, f func(T) bool) int { n := 0; for _, x := range s { if f(x) { n++ } }; return n }
func UseFunc() int { return Count[string](nil, nil) }
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"(default : (Slice Rec))", "(default : (Slice GoString))"} {
		if !strings.Contains(res.Gen, want) {
			t.Errorf("want %s in:\n%s", want, res.Gen)
		}
	}
	for _, bad := range []string{"(default : (Slice T))", "(none : (Option (T"} {
		if strings.Contains(res.Gen, bad) {
			t.Errorf("unbound type parameter %s in:\n%s", bad, res.Gen)
		}
	}
}
