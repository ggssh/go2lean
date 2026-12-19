package mutate

import (
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
	"testing"
)

const src = `package p

type T struct{ n int }

//lean:ensures result >= 0
func F(a []int, i, n int) (int, error) {
	s := 0
	if i < n && n > 0 {
		s += a[i] // kept
		s = s - a[i+1]
	}
	for j := 0; j <= n; j++ {
		s++
	}
	g := func() T { return T{1} }
	_ = g
	return s, nil
}
`

func mutants(t *testing.T) []Mutant {
	t.Helper()
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range f.Decls {
		if fd, ok := d.(*ast.FuncDecl); ok {
			return Func(fset, []byte(src), fd)
		}
	}
	t.Fatal("no function")
	return nil
}

func TestFunc(t *testing.T) {
	ms := mutants(t)
	var got []string
	for _, m := range ms {
		got = append(got, m.Kind+" "+m.Pos.String()+" "+m.Desc)
		// One change, the comments are there, and each line has its number.
		if string(m.Src) == src {
			t.Errorf("%s: no change", m.Desc)
		}
		if strings.Count(string(m.Src), "\n") != strings.Count(src, "\n") {
			t.Errorf("%s: the lines changed", m.Desc)
		}
		for _, c := range []string{"//lean:ensures result >= 0", "// kept"} {
			// A statement goes with the comments in it.
			if !strings.Contains(string(m.Src), c) && !(m.Kind == Delete && m.Pos.Line == 8) {
				t.Errorf("%s: the comment %q is gone", m.Desc, c)
			}
		}
		if _, err := parser.ParseFile(token.NewFileSet(), "p.go", m.Src, 0); err != nil {
			t.Errorf("%s: %v", m.Desc, err)
		}
	}
	want := []string{
		"delete p.go:8:2 `if i < n && n > 0 { s += a[i] // kept s = s - a[i+1] }` is deleted",
		"negate p.go:8:5 `if i < n && n > 0` becomes `if !(i < n && n > 0)`",
		"compare p.go:8:7 `i < n` becomes `i <= n`",
		"logic p.go:8:11 `i < n && n > 0` becomes `i < n || n > 0`",
		"compare p.go:8:16 `n > 0` becomes `n >= 0`",
		"delete p.go:9:3 `s += a[i]` is deleted",
		"arith p.go:9:5 `s += a[i]` becomes `s -= a[i]`",
		"index p.go:9:10 `a[i]` becomes `a[i+1]`",
		"delete p.go:10:3 `s = s - a[i+1]` is deleted",
		"arith p.go:10:9 `s - a[i+1]` becomes `s + a[i+1]`",
		"index p.go:10:13 `a[i+1]` becomes `a[i]`",
		"arith p.go:10:14 `i+1` becomes `i-1`",
		"compare p.go:12:16 `j <= n` becomes `j < n`",
		"arith p.go:12:23 `j++` becomes `j--`",
		"delete p.go:13:3 `s++` is deleted",
		"arith p.go:13:4 `s++` becomes `s--`",
		"zero p.go:15:25 `return T{1}` becomes `return *new(T)`",
		"delete p.go:16:2 `_ = g` is deleted",
		"zero p.go:17:9 `return s, nil` becomes `return 0, nil`",
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Errorf("got:\n%s\nwant:\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
}

func TestSpread(t *testing.T) {
	ms := mutants(t)
	sp := Spread(ms)
	if len(sp) != len(ms) {
		t.Fatalf("Spread gives %d mutants of %d", len(sp), len(ms))
	}
	// The first mutants are one of each kind.
	seen := map[string]bool{}
	for _, m := range sp[:7] {
		if seen[m.Kind] {
			t.Errorf("Spread: two mutants of kind %s in the first 7", m.Kind)
		}
		seen[m.Kind] = true
	}
}
