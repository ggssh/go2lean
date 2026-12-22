package translate

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const localReflectExample = `package fieldread
import "reflect"
type config struct { Count int8; Other string }
func Change(x int64) (int64, int64, string) {
 c := config{Count: 1, Other: "keep"}
 p := reflect.ValueOf(&c).Elem().Field(0)
 q := reflect.Indirect(reflect.ValueOf(&c)).Field(0)
 p.SetInt(x)
 before := q.Int()
 c.Count = 5
 after := p.Int()
 return before, after, c.Other
}
`

func TestReflectLocalFieldLowering(t *testing.T) {
	r, err := Sources(map[string][]byte{"input.go": []byte(localReflectExample)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(r.Gen, "with Count :=") ||
		strings.Contains(r.Gen, "Std.reflect") {
		t.Fatalf("expected ordinary field update and reads:\n%s", r.Gen)
	}
}

func TestReflectLocalFieldRejectedUses(t *testing.T) {
	tests := map[string]string{
		"captured handle":           `func F() func() int64 {var c config; v:=reflect.ValueOf(&c).Elem().Field(0); return func() int64 {return v.Int()}}`,
		"shadowed root":             `func F() int64 {var c config; v:=reflect.ValueOf(&c).Elem().Field(0); {c:=config{Count:7}; _ = c; return v.Int()}}`,
		"replaced handle":           `func F() int64 {var c,d config; v:=reflect.ValueOf(&c).Elem().Field(0); v=reflect.ValueOf(&d).Elem().Field(0); return v.Int()}`,
		"immediate struct snapshot": `func F() int64 {var c config; return reflect.ValueOf(c).Field(0).Int()}`,
		"snapshot handle":           `func F() int64 {var c config; v:=reflect.ValueOf(c).Field(0); c.Count=9; return v.Int()}`,
		"retained handle":           `func F() reflect.Value{var c config;return reflect.ValueOf(&c).Elem().Field(0)}`,
		"unexported setter": `type private struct{count int64}
func F(){var c private;reflect.ValueOf(&c).Elem().Field(0).SetInt(2)}`,
		"copied receiver setter": `func F(){var c config;reflect.ValueOf(c).Field(0).SetInt(2)}`,
		"runtime index":          `func F(i int) int64{var c config;return reflect.ValueOf(&c).Elem().Field(i).Int()}`,
		"out of bounds":          `func F() int64{var c config;return reflect.ValueOf(&c).Elem().Field(4).Int()}`,
	}
	for name, body := range tests {
		t.Run(name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte(localReflectExample + body)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "reflect.") {
				t.Fatalf("want reflection error, got %v", err)
			}
		})
	}
}

func TestReflectFieldRequiresStandardConstructors(t *testing.T) {
	src := `package reflect
import r "reflect"
type probe struct{}
var fake probe
func (probe) Indirect(r.Value) r.Value { return r.Value{} }
type record struct{ Count int64 }
func F() int64 {
	c := record{Count: 7}
	return fake.Indirect(r.ValueOf(&c)).Field(0).Int()
}
func G() int64 {
	c := record{Count: 7}
	return r.Indirect(r.ValueOf(&c)).Field(0).Int()
}
`
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "input.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	info := &types.Info{
		Types:      map[ast.Expr]types.TypeAndValue{},
		Uses:       map[*ast.Ident]types.Object{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
	}
	conf := types.Config{Importer: newImporter(fset, &Options{})}
	pkg, err := conf.Check("reflect", fset, []*ast.File{file}, info)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range file.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok || f.Name.Name == "Indirect" {
			continue
		}
		result := f.Body.List[1].(*ast.ReturnStmt).Results[0].(*ast.CallExpr)
		field := result.Fun.(*ast.SelectorExpr).X.(*ast.CallExpr)
		indirect := field.Fun.(*ast.SelectorExpr).X.(*ast.CallExpr)
		_, got := reflectedPointerInput(pkg, info, indirect)
		if want := f.Name.Name == "G"; got != want {
			t.Errorf("%s: recognized pointer input = %v, want %v", f.Name.Name, got, want)
		}
	}
}

func TestReflectFieldDoesNotRewriteSystems(t *testing.T) {
	src := strings.Replace(localReflectExample, "func Change", "//lean:may_panic\nfunc Change", 1) + `
//lean:system
func System() {}
`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "reflect.") {
		t.Fatalf("want the original rejection in a concurrent package, got %v", err)
	}
}

func TestStaticReflectFieldMetadata(t *testing.T) {
	src := `package fieldmeta
import "reflect"
type record struct{ First string; second int64; Small int8 }
func Count() int { return reflect.TypeOf((*record)(nil)).Elem().NumField() }
func Narrow() int8 {var x record; reflect.ValueOf(&x).Elem().Field(2).SetInt(128); return x.Small}
func Nil(p *int) bool { return reflect.ValueOf(p).IsNil() }
func Valid(p *int) bool { return reflect.Indirect(reflect.ValueOf(p)).IsValid() }
func Name() string { return reflect.TypeOf((*record)(nil)).Elem().Field(1).Name }
func Path() string { return reflect.TypeOf((*record)(nil)).Elem().Field(0).PkgPath }
func LiveCount() int {var x record; _ = x;return reflect.ValueOf(&x).Elem().NumField()}
`
	r, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(r.Gen, "Std.reflect") || !strings.Contains(r.Gen, "def LiveCount") {
		t.Fatalf("metadata was not lowered:\n%s", r.Gen)
	}
}

func TestReflectFieldMetadataDoesNotEraseSiblingEvaluation(t *testing.T) {
	src := `package fieldmeta
import "reflect"
type record struct{ First string }
func Count(i int,a [1]string) int {
 return len([2]string{reflect.TypeOf((*record)(nil)).Elem().Field(0).Name,a[i]})
}
`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil {
		t.Fatal("reflection inside array len must not hide a potentially panicking index")
	}
}

func TestReflectPrivateFieldPathOutsideDeclaringLibrary(t *testing.T) {
	cases := []struct {
		name  string
		dir   string
		files map[string]string
	}{
		{"command", "", map[string]string{"main.go": `package main
import "reflect"
type fields struct{ private int }
func Path() string { return reflect.TypeOf((*fields)(nil)).Elem().Field(0).PkgPath }
func main(){}
`}},
		{"inherited", "subject", map[string]string{
			"origin/origin.go": `package origin
type Record struct{ private int }
`,
			"subject/subject.go": `package subject
import ("reflect"; "example.org/reflectfields/origin")
type fields origin.Record
func Path() string { return reflect.TypeOf((*fields)(nil)).Elem().Field(0).PkgPath }
`}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			tc.files["go.mod"] = "module example.org/reflectfields\n\ngo 1.24\n"
			for p, src := range tc.files {
				file := filepath.Join(root, p)
				if err := os.MkdirAll(filepath.Dir(file), 0o700); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(file, []byte(src), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			if _, err := Dir(filepath.Join(root, tc.dir), Options{}); err == nil || !strings.Contains(err.Error(), "reflect.") {
				t.Fatalf("want private field path rejection, got %v", err)
			}
		})
	}
}

func TestStaticReflectScalarFieldType(t *testing.T) {
	src := `package fieldmeta
import "reflect"
type record struct { First int8 }
func Kind() reflect.Kind {
 return reflect.TypeOf((*record)(nil)).Elem().Field(0).Type.Kind()
}
`
	r, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(r.Gen, "Std.reflectTypeOf (some (.int8") {
		t.Fatalf("lost field type:\n%s", r.Gen)
	}
}
