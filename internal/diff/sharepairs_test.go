package diff

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The differential test of two names for one memory (issue #913): the names
// come from one value that the program does not use again, so the checks of
// a copy and its place (TestAliasing) do not see them. Each case makes x and
// y in one of the ways of pairMakers, then uses them in one of the ways of
// pairUses. A case that go2lean accepts must give the same results in Go and
// in the Lean model. The cases that only read, and the cases of the maker
// with two different values, are the usual programs: go2lean must accept
// them.

// pairMaker makes the names x and y: the declarations of the case, where @
// is the name of the case, K its type and NEW a new value of it, the
// statements before the uses, and the text of x and y.
type pairMaker struct {
	name  string
	decls string
	stmts string
	x, y  string
	// own: x and y share nothing.
	own bool
	// rejected: go2lean rejects the maker itself, for some kinds or all.
	rejected bool
}

var pairMakers = []pairMaker{
	{name: "results", decls: "func mk_@() (K, K) {\n\tv := NEW\n\treturn v, v\n}\n", stmts: "x, y := mk_@()", x: "x", y: "y"},
	{name: "named", decls: "func mk_@() (a, b K) {\n\ta = NEW\n\tb = a\n\treturn\n}\n", stmts: "x, y := mk_@()", x: "x", y: "y"},
	{name: "dup", decls: "func mk_@(v K) (K, K) { return v, v }\n", stmts: "x, y := mk_@(NEW)", x: "x", y: "y"},
	{name: "pass", decls: "func in_@() (K, K) {\n\tv := NEW\n\treturn v, v\n}\n\nfunc mk_@() (K, K) {\n\ta, b := in_@()\n\treturn b, a\n}\n",
		stmts: "x, y := mk_@()", x: "x", y: "y"},
	{name: "branch", decls: "func mk_@(n int) (K, K) {\n\tv := NEW\n\tif n > 0 {\n\t\treturn v, v\n\t}\n\treturn v, NEW\n}\n", stmts: "x, y := mk_@(1)", x: "x", y: "y"},
	{name: "struct", decls: "type W_@ struct{ a, b K }\n\nfunc mk_@() W_@ {\n\tv := NEW\n\treturn W_@{v, v}\n}\n", stmts: "w := mk_@()", x: "w.a", y: "w.b"},
	{name: "ptr", decls: "type W_@ struct{ a, b K }\n\nfunc mk_@() *W_@ {\n\tv := NEW\n\treturn &W_@{a: v, b: v}\n}\n", stmts: "w := mk_@()", x: "w.a", y: "w.b"},
	{name: "mixed", decls: "type W_@ struct{ a K }\n\nfunc mk_@() (W_@, K) {\n\tv := NEW\n\treturn W_@{v}, v\n}\n", stmts: "w, y := mk_@()", x: "w.a", y: "y"},
	{name: "locals", stmts: "v := NEW\n\tx, y := v, v", x: "x", y: "y"},
	{name: "local", decls: "type W_@ struct{ a, b K }\n", stmts: "v := NEW\n\tw := W_@{v, v}", x: "w.a", y: "w.b"},
	{name: "array", stmts: "v := NEW\n\tw := [2]K{v, v}", x: "w[0]", y: "w[1]"},
	{name: "slice", stmts: "v := NEW\n\tw := []K{v, v}", x: "w[0]", y: "w[1]"},
	{name: "append", decls: "func mk_@() []K {\n\tvar w []K\n\tv := NEW\n\tw = append(w, v, v)\n\treturn w\n}\n", stmts: "w := mk_@()", x: "w[0]", y: "w[1]", rejected: true},
	{name: "loop", decls: "func mk_@() []K {\n\tvar w []K\n\tv := NEW\n\tfor range 2 {\n\t\tw = append(w, v)\n\t}\n\treturn w\n}\n", stmts: "w := mk_@()", x: "w[0]", y: "w[1]"},
	{name: "fields", decls: "type W_@ struct{ a, b K }\n\nfunc set_@(w *W_@) {\n\tv := NEW\n\tw.a, w.b = v, v\n}\n",
		stmts: "w := &W_@{}\n\tset_@(w)", x: "w.a", y: "w.b", rejected: true},
	{name: "calls", decls: "func id_@(v K) K { return v }\n\nfunc mk_@() (K, K) {\n\tv := NEW\n\treturn id_@(v), id_@(v)\n}\n", stmts: "x, y := mk_@()", x: "x", y: "y"},
	{name: "generic", decls: "func dup_@[T any](v T) (T, T) { return v, v }\n", stmts: "x, y := dup_@(NEW)", x: "x", y: "y"},
	{name: "push", decls: "type S_@[T any] struct{ items []T }\n\nfunc (s *S_@[T]) Push(v T) { s.items = append(s.items, v) }\n",
		stmts: "v := NEW\n\tw := &S_@[K]{}\n\tw.Push(v)\n\tw.Push(v)", x: "w.items[0]", y: "w.items[1]"},
	{name: "twice", decls: "type S_@[T any] struct{ a, b T }\n\nfunc (s *S_@[T]) Set(v T) {\n\ts.a = v\n\ts.b = v\n}\n",
		stmts: "w := &S_@[K]{}\n\tw.Set(NEW)", x: "w.a", y: "w.b"},
	{name: "trusted", decls: "//lean:trusted\nfunc mk_@() (K, K) {\n\tv := NEW\n\treturn v, v\n}\n", stmts: "x, y := mk_@()", x: "x", y: "y"},
	{name: "value", decls: "func in_@() (K, K) {\n\tv := NEW\n\treturn v, v\n}\n\nfunc mk_@(f func() (K, K)) (K, K) { return f() }\n",
		stmts: "x, y := mk_@(in_@)", x: "x", y: "y", rejected: true},
	{name: "literal", stmts: "f := func() (K, K) {\n\t\tv := NEW\n\t\treturn v, v\n\t}\n\tx, y := f()", x: "x", y: "y", rejected: true},
	{name: "own", decls: "func mk_@() (K, K) { return NEW, NEW }\n", stmts: "x, y := mk_@()", x: "x", y: "y", own: true},
	{name: "ownstruct", decls: "type W_@ struct{ a, b K }\n\nfunc mk_@() *W_@ { return &W_@{a: NEW, b: NEW} }\n", stmts: "w := mk_@()", x: "w.a", y: "w.b", own: true},
	{name: "ownpush", decls: "type S_@[T any] struct{ items []T }\n\nfunc (s *S_@[T]) Push(v T) { s.items = append(s.items, v) }\n",
		stmts: "w := &S_@[K]{}\n\tw.Push(NEW)\n\tw.Push(NEW)", x: "w.items[0]", y: "w.items[1]", own: true},
}

// pairUses are the statements after the pair, and the result.
var pairUses = []struct {
	name  string
	write bool // one name writes the memory
	make  func(k aliasKind, x, y string) (string, string)
}{
	{"read", false, func(k aliasKind, x, y string) (string, string) { return "", k.read(x) + " + 100*(" + k.read(y) + ")" }},
	{"first", true, func(k aliasKind, x, y string) (string, string) {
		return k.write(x, "7"), k.read(x) + " + 100*(" + k.read(y) + ")"
	}},
	{"second", true, func(k aliasKind, x, y string) (string, string) {
		return k.write(y, "7"), k.read(x) + " + 100*(" + k.read(y) + ")"
	}},
	{"branch", true, func(k aliasKind, x, y string) (string, string) {
		return "if n := " + k.read(x) + "; n > 0 {\n\t\t" + k.write(x, "7") + "\n\t}", k.read(y)
	}},
	{"loop", true, func(k aliasKind, x, y string) (string, string) {
		return "n := 0\n\tfor range 2 {\n\t\tn = n*100 + " + k.read(y) + "\n\t\t" + k.write(x, "7") + "\n\t}", "n + " + k.read(x)
	}},
	{"grow", true, func(k aliasKind, x, y string) (string, string) {
		if k.grow == nil {
			return "", ""
		}
		return k.grow(x) + "\n\t" + strings.Replace(k.grow(y), "6", "8", 1), "last(" + sliceOf(k, x) + ") + 100*last(" + sliceOf(k, y) + ")"
	}},
}

func sliceOf(k aliasKind, x string) string {
	if k.name == "st" {
		return x + ".items"
	}
	return x
}

func pairCases() (cases []aliasCase, makers map[string]pairMaker, writes map[string]bool) {
	makers, writes = map[string]pairMaker{}, map[string]bool{}
	for _, k := range aliasKinds {
		for _, m := range pairMakers {
			for _, u := range pairUses {
				use, res := u.make(k, m.x, m.y)
				if res == "" {
					continue
				}
				name := "pr_" + k.name + "_" + m.name + "_" + u.name
				r := strings.NewReplacer("@", name, "NEW", k.val, "K", k.typ)
				src := fmt.Sprintf("package aliasgen\n\n%s\n//lean:ensures true\nfunc Case_%s() int {\n\t%s\n\t%s\n\treturn %s\n}\n",
					r.Replace(m.decls), name, r.Replace(m.stmts), use, res)
				cases = append(cases, aliasCase{name, src})
				makers[name], writes[name] = m, u.write
			}
		}
	}
	return cases, makers, writes
}

func TestSharePairs(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	cases, makers, writes := pairCases()
	all := t.TempDir()
	writeAliasPkg(t, all, cases)
	last := "package aliasgen\n\nfunc last(s []int) int {\n\tif len(s) == 0 {\n\t\treturn 0\n\t}\n\treturn s[len(s)-1]\n}\n"
	write := func(dir string) {
		if err := os.WriteFile(filepath.Join(dir, "last.go"), []byte(last), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write(all)
	rejected := map[string]string{}
	_, err := translate.Dir(all, translate.Options{})
	var joined interface{ Unwrap() []error }
	if err != nil && !errors.As(err, &joined) {
		t.Fatal(err)
	}
	if joined != nil {
		for _, e := range joined.Unwrap() {
			var te *translate.Error
			if !errors.As(e, &te) {
				t.Fatal(e)
			}
			name, ok := strings.CutPrefix(strings.TrimSuffix(filepath.Base(te.Pos.Filename), ".go"), "case_")
			if !ok {
				t.Fatalf("an error outside the cases: %v", te)
			}
			rejected[name] = te.Msg
		}
	}
	var run []aliasCase
	for _, c := range cases {
		m, why := makers[c.name], rejected[c.name]
		switch {
		case why == "":
			if m.name != "trusted" { // no model to run
				run = append(run, c)
			}
			if !m.own && writes[c.name] {
				t.Errorf("%s: accepted, but a write through one name is seen through the other", c.name)
			}
		case !m.rejected && (m.own || !writes[c.name]):
			t.Errorf("%s: rejected, but Go and the model agree: %s", c.name, why)
		}
	}
	t.Logf("%d cases: %d rejected, %d run", len(cases), len(rejected), len(run))
	if len(run) == 0 {
		return
	}
	dir := t.TempDir()
	writeAliasPkg(t, dir, run)
	write(dir)
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 1, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < len(run) {
		t.Errorf("%d calls, want %d or more", rep.Calls, len(run))
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
}
