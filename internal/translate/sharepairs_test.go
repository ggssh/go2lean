package translate

import (
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/kitproj/go2lean/internal/golden"
)

// The rules of the pairs of sharepairs.go that a program reaches only when
// two paths of the control flow give the same pair in different ways.

func shareVar(name string) *types.Var {
	return types.NewVar(token.NoPos, nil, name, types.NewSlice(types.Typ[types.Int]))
}

// TestSharePairAdd: a pair that comes two times keeps the weaker claim of
// each one, in both orders.
func TestSharePairAdd(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	strong := sharePair{a: sharePlace{v: x}, b: sharePlace{v: y}, exact: true, param: true}
	weak := sharePair{a: sharePlace{v: x}, b: sharePlace{v: y}, cell: true, aLong: true, bLong: true}
	for _, order := range [][]sharePair{{strong, weak}, {weak, strong}, {strong, weak.flip()}} {
		ids, s := newShareIDs(), newShareState()
		for _, p := range order {
			s.add(ids, p)
		}
		got := s.sorted()
		if len(got) != 1 {
			t.Fatalf("%d pairs, want 1", len(got))
		}
		if p := got[0]; p.exact || p.param || !p.cell || !p.aLong || !p.bLong {
			t.Errorf("the pair is %+v, want the weaker claim of both", p)
		}
		if s.add(ids, strong) {
			t.Error("a stronger claim changes the state")
		}
	}
}

// TestSharePairCut: a place that is cut is not exact.
func TestSharePairCut(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	long := []string{".a", "*", ".a", "*", ".a", "*", ".a"}
	for _, p := range []sharePair{
		{a: sharePlace{v: x, path: long}, b: sharePlace{v: y}, exact: true},
		{a: sharePlace{v: x}, b: sharePlace{v: y, path: long}, exact: true},
	} {
		s := newShareState()
		s.add(newShareIDs(), p)
		got := s.sorted()[0]
		if got.exact || len(got.a.path)+len(got.b.path) != maxShareSteps {
			t.Errorf("the pair is %+v", got)
		}
	}
	// A state with too many pairs is cut, and no memory is lost.
	ids, s := newShareIDs(), newShareState()
	for i := 0; i <= maxSharePairs; i++ {
		s.add(ids, sharePair{a: sharePlace{v: x, path: []string{"s[]"}}, b: sharePlace{v: shareVar("v"), path: []string{".a", "*", ".a"}}, exact: true})
	}
	if got := s.bound(ids, 0); got.size() != maxSharePairs+1 {
		t.Errorf("%d pairs, want one for each variable", got.size())
	}
}

func TestSameStep(t *testing.T) {
	for _, c := range []struct {
		a, b string
		want bool
	}{
		{".a", ".a", true}, {".a", ".b", false}, {"*", "*", true}, {"*", ".a", false},
		{"s[]", "s[0]", true}, {"s[0]", "s[0]", true}, {"s[0]", "s[1]", false},
		{"s[]", "a[]", false}, {"s[]", "k[]", false}, {"k[]", "k[]", true},
		// This pass of a loop, an earlier pass, and another loop.
		{"s[@1]", "s[@1]", true}, {"s[@1]", "s[<1]", false}, {"s[<1]", "s[<1]", true},
		{"s[@1]", "s[@2]", true}, {"s[@1]", "s[<2]", true}, {"s[@1]", "s[0]", true}, {"s[<1]", "s[]", true},
	} {
		if got := sameStep(c.a, c.b); got != c.want {
			t.Errorf("sameStep(%s, %s) = %v", c.a, c.b, got)
		}
		if got := sameStep(c.b, c.a); got != c.want {
			t.Errorf("sameStep(%s, %s) = %v", c.b, c.a, got)
		}
	}
}

// TestShareMeets: the memory of x.a is the memory of y.a for an exact pair
// x, y, and any memory of y for another one.
func TestShareMeets(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	for _, exact := range []bool{true, false} {
		for _, flip := range []bool{true, false} {
			p := sharePair{a: sharePlace{v: x}, b: sharePlace{v: y}, exact: exact, aLong: true}
			if flip {
				p = p.flip()
			}
			s := newShareState()
			s.add(newShareIDs(), p)
			m := s.meets(sharePlace{v: x, path: []string{"*", ".a"}})
			if len(m) != 1 {
				t.Fatalf("%d places, want 1", len(m))
			}
			want := 0
			if exact {
				want = 2
			}
			if m[0].y.v != y || len(m[0].y.path) != want || m[0].pair.cell != exact || m[0].pair.aLong == exact {
				t.Errorf("exact %v: %+v", exact, m[0])
			}
			if len(s.meets(sharePlace{v: shareVar("z")})) != 0 {
				t.Error("another variable has a pair")
			}
		}
	}
}

// TestSharePairsAcrossPackages translates testdata/sharepairspkg/app, which
// writes memory with two names from a function of package lib. Run with
// -update to write the expected file.
func TestSharePairsAcrossPackages(t *testing.T) {
	dir := filepath.Join("testdata", "sharepairspkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}

// TestSharePairsEnds: the check of a body with loops in loops comes to an
// end. The first programs have the shapes of four programs of the golean
// corpus (labeled-continue-range-map-block, sweep-s14-routes, misc and
// continue-label), where each pass of the outer loop gave new pairs.
func TestSharePairsEnds(t *testing.T) {
	// A body with more pairs than the check keeps.
	var fields, sets, takes strings.Builder
	for i := range 75 {
		n := string(rune('a'+i%26)) + strings.Repeat("x", i/26)
		fields.WriteString(n + " *big\n")
		sets.WriteString("b." + n + " = c\n")
		takes.WriteString("if b." + n + " != nil { c = b." + n + " }\n")
	}
	for _, c := range []struct{ name, src string }{
		{"continue-slice", `//lean:trusted
func Find(xs [][]int) int {
outer:
	for _, r := range xs {
		for _, v := range r {
			if v < 0 {
				continue outer
			}
		}
		return len(r)
	}
	return 0
}`},
		{"continue-map", `//lean:trusted
func Count(n int) int {
	m := map[int]int{1: 10, 2: 20}
	c := 0
outer:
	for i := 0; i < n; i++ {
		for k := range m {
			_ = k
			c++
			continue outer
		}
	}
	return c
}`},
		{"continue-map-slice", `//lean:trusted
func Sum(m map[string][]int) int {
	c := 0
outer:
	for _, r := range m {
		for _, v := range r {
			if v == 2 {
				continue outer
			}
			c += v
		}
	}
	return c
}`},
		{"continue-write", `//lean:trusted
func Bias(rows [][]int) {
outer:
	for y, row := range rows {
		for x, v := range row {
			if v == -1 {
				continue outer
			}
			row[x] = v + x*10 + y
		}
	}
}`},
		{"break-map", `//lean:trusted
func Last(m map[string]map[string][]int) (l []int) {
outer:
	for _, r := range m {
		for _, v := range r {
			for range v {
				l = v
				break outer
			}
		}
	}
	return l
}`},
		{"goto", `//lean:trusted
func Again(xs [][]int) (l []int) {
again:
	for _, r := range xs {
		for range r {
			if len(l) == 0 {
				l = r
				goto again
			}
		}
	}
	return l
}`},
		{"many-pairs", "type big struct {\n" + fields.String() + "}\n//lean:trusted\nfunc Many(b, c *big, n int) *big {\nfor range n {\nfor range n {\n" +
			sets.String() + takes.String() + "}\n}\nreturn c\n}"},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := t.TempDir()
			src := "package p\n\n//lean:ensures result == 1\nfunc F() int { return 1 }\n\n" + c.src + "\n"
			for name, text := range map[string]string{"go.mod": "module example.com/p\n\ngo 1.24\n", "p.go": src} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			done := make(chan error, 1)
			go func() {
				_, err := Dir(dir, Options{})
				done <- err
			}()
			select {
			case err := <-done:
				if err != nil && strings.Contains(err.Error(), "internal error") {
					t.Error(err)
				}
			case <-time.After(time.Minute):
				t.Fatal("the check does not come to an end")
			}
		})
	}
}
