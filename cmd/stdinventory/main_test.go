package main

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestRegistry(t *testing.T) {
	rows, err := inventory()
	if err != nil {
		t.Fatal(err)
	}
	if err := apply(rows, status); err != nil {
		t.Fatal(err)
	}
	for key, kind := range map[string]string{"math.Pi": "const", "io.EOF": "var", "os.File": "type", "bytes.Buffer.Write": "method", "encoding/binary.bigEndian.Uint16": "method", "io.Reader.Read": "method", "strings.Split": "func"} {
		if r := rows[key]; r == nil || r.Kind != kind {
			t.Errorf("%s should be %s, got %+v", key, kind, r)
		}
	}
	// sys.go handles these directly, outside stdModels and libPackages.
	for _, key := range []string{"time.UTC", "time.Local", "time.Sleep", "os.Args", "os.Stdin", "os.Stdout", "os.Stderr", "os.Exit"} {
		if r := rows[key]; r == nil || r.Model == "" || r.Status == "not yet" {
			t.Errorf("%s lacks a system mapping", key)
		}
	}
	// Check the actual declarations, not mere mentions in comments or specifications.
	decl := regexp.MustCompile(`(?m)^(?:@\[[^\n]*?\] )?(?:noncomputable )?(?:def|abbrev|opaque|structure|inductive) ([\w.]+)`)
	symbols := map[string]map[string]bool{}
	for k, r := range rows {
		if r.Model == "" {
			continue
		}
		file, sym, ok := strings.Cut(r.Model, ":")
		if !ok || !filepath.IsLocal(file) {
			t.Fatalf("%s: invalid reference %s", k, r.Model)
		}
		if symbols[file] == nil {
			src, err := os.ReadFile(filepath.Join("..", "..", "lean", "Go2Lean", file))
			if err != nil {
				t.Fatal(err)
			}
			symbols[file] = map[string]bool{}
			for _, m := range decl.FindAllSubmatch(src, -1) {
				symbols[file][string(m[1])] = true
			}
		}
		if !symbols[file][sym] {
			t.Errorf("%s: missing %s", k, r.Model)
		}
		if (r.Status == "translated") != strings.HasPrefix(file, "Gen/") {
			t.Errorf("%s: inconsistent origin %s", k, r.Model)
		}
	}
	// Discover new registrations from the AST, without exposing translator internals.
	for _, m := range registry(t, "translate.go", "stdModels") {
		key := literal(m.Key)
		d := rows[key]
		if d == nil || d.Status == "not yet" {
			t.Errorf("missing stdModels entry %s", key)
			continue
		}
		target := field(m.Value, "lean")
		if expr, ok := target.(*ast.BinaryExpr); ok {
			if literal(expr.Y) != ".Unicode."+d.Name || d.Model != "Gen/Unicode.lean:"+d.Name {
				t.Errorf("%s: unsupported alias", key)
			}
			continue
		}
		lean := literal(target)
		if sym, ok := strings.CutPrefix(lean, "Std."); ok && !strings.HasSuffix(d.Model, ":"+sym) {
			t.Errorf("%s: want %s, got %s", key, sym, d.Model)
		}
	}
	for _, m := range registry(t, "lib.go", "libPackages") {
		pkg, module := literal(m.Key), literal(field(m.Value, "module"))
		for _, entry := range field(m.Value, "funcs").(*ast.CompositeLit).Elts {
			name := literal(entry.(*ast.KeyValueExpr).Key)
			key := pkg + "." + name
			if d := rows[key]; d == nil || d.Status != "translated" || d.Model != "Gen/"+module+".lean:"+name {
				t.Errorf("%s: stale libPackages entry", key)
			}
		}
	}
}

func registry(t *testing.T, file, name string) []*ast.KeyValueExpr {
	t.Helper()
	f, err := parser.ParseFile(token.NewFileSet(), filepath.Join("..", "..", "internal", "translate", file), nil, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	var rows []*ast.KeyValueExpr
	ast.Inspect(f, func(n ast.Node) bool {
		v, ok := n.(*ast.ValueSpec)
		if ok && v.Names[0].Name == name {
			for _, e := range v.Values[0].(*ast.CompositeLit).Elts {
				rows = append(rows, e.(*ast.KeyValueExpr))
			}
		}
		return true
	})
	if len(rows) == 0 {
		t.Fatalf("no %s in %s", name, file)
	}
	return rows
}
func field(v ast.Expr, name string) ast.Expr {
	for _, e := range v.(*ast.CompositeLit).Elts {
		kv := e.(*ast.KeyValueExpr)
		if kv.Key.(*ast.Ident).Name == name {
			return kv.Value
		}
	}
	return nil
}
func literal(v ast.Expr) string { return strings.Trim(v.(*ast.BasicLit).Value, "\"") }

func TestUseWeights(t *testing.T) {
	dir := t.TempDir()
	for path, src := range map[string]string{
		"go.mod": "module example.org/calls\n\ngo 1.24\n",
		"calls.go": `package calls
 import (s "strings"; "slices"; "hash"; "io")
 func check(h hash.Hash, w io.Writer) {
 s.Contains("", "x")
 s.Contains("x", "x")
 slices.Clone[[]int]([]int{})
 h.Write(nil)
 w.Write(nil)
 f:=s.Clone
 f("")
 }`,
		"calls_test.go": `package calls
 import "strings"
 func testOnly(){strings.Contains("","")}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	rows := map[string]*row{
		"strings.Contains": {Package: "strings", Status: "modelled", Fidelity: "exact"},
		"strings.Clone":    {Package: "strings", Status: "modelled"},
		"slices.Clone":     {Package: "slices", Status: "not yet"},
		"io.Writer.Write":  {Package: "io", Status: "modelled", Fidelity: "assumption"},
	}
	for _, survey := range []bool{false, true} {
		if err := calls(dir, rows, survey); err != nil {
			t.Fatal(err)
		}
	}
	r := summarize(rows, true)
	c := r.Total
	if c.Corpus != 5 || c.CorpusMapped != 4 || c.CorpusRestricted != 1 || c.CorpusExact != 2 || c.Survey != 5 || c.SurveyMapped != 4 || c.SurveyRestricted != 1 || r.Packages["strings"].Corpus != 2 {
		t.Fatalf("unexpected counts %+v", c)
	}
	if r.Rows[0].Package != "io" || r.Rows[3].Corpus != 0 {
		t.Fatalf("wrong order: %+v", r.Rows)
	}
}

func TestStatusValidation(t *testing.T) {
	const good = "a.F\tmodelled\texact\tA.lean:f\twithin preconditions\n"
	for _, data := range []string{good + good, strings.Replace(good, "a.F", "b.G", 1), strings.Replace(good, "exact", "maybe", 1), "a.F\trejected\trejected\t\t\n"} {
		if apply(map[string]*row{"a.F": {Status: "not yet"}}, []byte(data)) == nil {
			t.Errorf("accepted %q", data)
		}
	}
	if ratio(2, 3) != "2/3 (66.66%)" || ratio(0, 0) != "n/a" {
		t.Fatal("rounding or missing denominator")
	}
	for _, p := range []string{"internal/x", "a/internal/b", "vendor/x"} {
		if public(p) {
			t.Errorf("%s is private", p)
		}
	}
}

// TestReflectRestricted: a call of reflect counts as exact only in the forms
// that the translator dispatches (#620).
func TestReflectRestricted(t *testing.T) {
	dir := t.TempDir()
	for path, src := range map[string]string{
		"go.mod": "module example.org/refl\n\ngo 1.24\n",
		"refl.go": `package refl
 import "reflect"
 type C int
 type embeddedTag struct { reflect.StructTag }
 func f(x any, n int, p *[]byte, c C, t reflect.Type, tag reflect.StructTag, embedded embeddedTag) {
 reflect.TypeOf(n).Kind()
 reflect.ValueOf(p).Type().Elem()
 reflect.TypeOf(nil)
 reflect.TypeOf(1)
 reflect.ValueOf(x).Kind()
 reflect.TypeOf(c)
 t.Kind()
 tag.Lookup("x")
 embedded.Lookup("x")
 reflect.StructTag.Lookup(tag, "x")
 }`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	rows := map[string]*row{}
	for _, k := range []string{"reflect.TypeOf", "reflect.ValueOf", "reflect.Type.Kind", "reflect.Type.Elem", "reflect.Value.Type", "reflect.Value.Kind", "reflect.StructTag.Lookup"} {
		rows[k] = &row{Package: "reflect", Status: "modelled", Fidelity: "exact"}
	}
	if err := calls(dir, rows, true); err != nil {
		t.Fatal(err)
	}
	c := summarize(rows, true).Total
	// TypeOf(n) and its Kind, ValueOf(p) with Type and Elem, TypeOf(nil)
	// TypeOf(1), and tag.Lookup are known (8). ValueOf(x) and its Kind,
	// TypeOf(c), t.Kind, and the other Lookup forms are restricted (6).
	if c.Survey != 14 || c.SurveyMapped != 14 || c.SurveyRestricted != 6 || c.SurveyExact != 8 {
		t.Fatalf("unexpected counts %+v", c)
	}
}

func TestReflectNamedInitializers(t *testing.T) {
	dir := t.TempDir()
	for path, src := range map[string]string{
		"go.mod": "module example.org/refl\n\ngo 1.24\n",
		"refl.go": `package refl
import "reflect"
type S struct{}
type I interface{ F() }
var s = reflect.TypeOf((*S)(nil)).Elem()
var i = reflect.TypeOf(new(I)).Elem()
var old = reflect.TypeOf("")
var wrong = reflect.TypeOf(1).Elem()
var exportedAsAny any = reflect.TypeOf((*S)(nil))
var Exported = reflect.TypeOf((*S)(nil))
var changed = reflect.TypeOf((*S)(nil)).Elem()
var addressed = reflect.TypeOf((*S)(nil))
var viaPointer = &addressed
func f(n *S) {
 changed = nil
 reflect.ValueOf(n).Type().Elem()
 type S struct{}
 reflect.TypeOf((*S)(nil)).Elem()
}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	rows := map[string]*row{}
	for _, k := range []string{"reflect.TypeOf", "reflect.Type.Elem", "reflect.ValueOf", "reflect.Value.Type"} {
		rows[k] = &row{Package: "reflect", Status: "modelled", Fidelity: "exact"}
	}
	if err := calls(dir, rows, true); err != nil {
		t.Fatal(err)
	}
	c := summarize(rows, false).Total
	if c.Survey != 17 || c.SurveyRestricted != 9 || c.SurveyExact != 8 {
		t.Fatalf("unexpected counts %+v", c)
	}
}

func TestReflectClosedTypeOf(t *testing.T) {
	dir := t.TempDir()
	for path, src := range map[string]string{
		"go.mod": "module example.org/refl\n\ngo 1.24\n",
		"refl.go": `package refl
import "reflect"
type S struct{ N int }
type F float64
var model = reflect.TypeOf(map[any][]any{})
var iface = reflect.TypeOf(new(any)).Elem()
var open = reflect.TypeOf(S{N: get()})
func get() int { return 1 }
func f(x any) {
 reflect.TypeOf(S{}).Name()
 reflect.TypeOf(F(0)).Kind()
 reflect.TypeOf(x).Kind()
 reflect.ValueOf(S{}).Type()
}`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	rows := map[string]*row{}
	for _, key := range []string{"reflect.TypeOf", "reflect.ValueOf", "reflect.Type.Elem", "reflect.Type.Kind", "reflect.Type.Name", "reflect.Value.Type"} {
		rows[key] = &row{Package: "reflect", Status: "modelled", Fidelity: "exact"}
	}
	if err := calls(dir, rows, true); err != nil {
		t.Fatal(err)
	}
	c := summarize(rows, false).Total
	if c.Survey != 12 || c.SurveyRestricted != 5 || c.SurveyExact != 7 {
		t.Fatalf("unexpected counts %+v", c)
	}
}
