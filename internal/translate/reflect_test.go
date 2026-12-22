package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const reflectedLocalSource = `package shortname

import "reflect"

type Local struct{}

func Path() string {
	return reflect.TypeOf((*Local)(nil)).Elem().PkgPath()
}
`

func TestReflectLocalPathRequiresGoPackage(t *testing.T) {
	for _, opts := range []Options{{}, {PkgPath: "example.org/unverified"}} {
		_, err := Sources(map[string][]byte{"input.go": []byte(reflectedLocalSource)}, opts)
		if err == nil || !strings.Contains(err.Error(), "without a verified runtime package path") {
			t.Fatalf("source-only translation should reject a local type with unknown path, got %v", err)
		}
	}
}

func TestReflectLocalPathIgnoresLayoutOverride(t *testing.T) {
	dir := t.TempDir()
	for file, src := range map[string]string{
		"go.mod":   "module example.org/actual\n\ngo 1.24\n",
		"input.go": reflectedLocalSource,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	res, err := Dir(dir, Options{PkgPath: "example.org/layout", ModulePath: "example.org/layout"})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(res.Gen, ".namedStruct "+stringLit("example.org/actual")) {
		t.Fatalf("generated descriptor did not use the Go package's import path:\n%s", res.Gen)
	}
}

func TestReflectClosedMetadataHelper(t *testing.T) {
	src := `package p
import "reflect"
func observe(v reflect.Value, t reflect.Type) int {
 if v.IsValid() && v.Type() == t { return 1 }
 return 0
}
func Kind() int {
 v := reflect.ValueOf(any(int8(22)))
 t := reflect.TypeOf(any(any(int8(12))))
 return observe(v,t)
}
`
	r, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(r.Gen, "Std.reflectValueOfInt (.int8") || !strings.Contains(r.Gen, "Std.reflectTypeOf (some (.int8") {
		t.Errorf("lost the dynamic int8 type in a known box:\n%s", r.Gen)
	}
}

func TestReflectUnknownBoundaries(t *testing.T) {
	for _, test := range []struct{ name, body, want string }{
		{"opaque box", `func Read(x any) reflect.Kind {return reflect.ValueOf(any(x)).Kind()}`, "dynamic type is not known"},
		{"opaque TypeOf", `func Read(x any) reflect.Kind {return reflect.TypeOf(any(x)).Kind()}`, "dynamic type is not known"},
		{"effectful new shape", `type S struct{ N int }
func Count() int {return 1}
func Read() reflect.Kind {return reflect.TypeOf(S{N: Count()}).Kind()}`, "the defined type"},
		{"runtime map size", `func Read(n int) reflect.Kind {
 return reflect.TypeOf(make(map[string]any, n)).Kind()
}`, "dynamic type is not known"},
		{"ValueOf struct literal", `type S struct{}
func Read() reflect.Kind {return reflect.ValueOf(S{}).Kind()}`, "the defined type"},
		{"function value", `func observe(v reflect.Value) bool {return v.IsValid()}
func Call() bool {f:=observe;return f(reflect.ValueOf(0))}`, "reflection helper used as a function value"},
		{"exported metadata parameter", `func Read(t reflect.Type) reflect.Kind {return t.Kind()}`, "outside the represented metadata"},
	} {
		t.Run(test.name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\nimport \"reflect\"\n" + test.body)}, Options{})
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("want %q, got %v", test.want, err)
			}
		})
	}
}
func TestReflectInitializerUsesImportedConstructor(t *testing.T) {
	src := `package reflect

import r "reflect"

func TypeOf(int) r.Type { return r.TypeOf("") }
var typ = TypeOf(0)
func Name() string { return typ.Name() }
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil {
		t.Fatalf("folded a local TypeOf call in a package initializer:\n%s", res.Gen)
	}
}
func TestReflectDispatchUsesImportedMethods(t *testing.T) {
	src := `package reflect

type StructTag string

func (StructTag) Get(string) string { return "custom" }
func (StructTag) Lookup(string) (string, bool) { return "custom", true }
func F() string { return StructTag("").Get("absent") }
func G() (string, bool) { return StructTag("").Lookup("absent") }
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(res.Gen, "Std.reflectStructTag") || !strings.Contains(res.Gen, "StructTag.Get") {
		t.Fatalf("expected the local StructTag methods:\n%s", res.Gen)
	}
}
