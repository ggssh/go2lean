package diff

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
	"testing"
)

// TestLiteral reads the Go literals of go2lean refute (issue #115) as
// values of the types of the parameters.
func TestLiteral(t *testing.T) {
	t.Parallel()
	src := `package p
type Kind uint8
type Pt struct { X, Y int; Name string }
const Max = 7
var vars struct {
	i int; i8 int8; u uint64; s string; b bool; k Kind; pt Pt
	xs []int; ks []Kind; pts []Pt; m map[string]int; bs []byte; a [3]int
	f float64; e error; pp *Pt
}`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := (&types.Config{}).Check("p", fset, []*ast.File{f}, nil)
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	defer testPkgMu.Unlock()
	testPkg = pkg
	st := pkg.Scope().Lookup("vars").Type().(*types.Struct)
	typ := func(name string) types.Type {
		for i := 0; i < st.NumFields(); i++ {
			if st.Field(i).Name() == name {
				return st.Field(i).Type()
			}
		}
		t.Fatalf("no field %s", name)
		return nil
	}
	for _, tc := range []struct{ field, lit, goLit, leanLit string }{
		{"i", "-5", "int(-5)", "(Int64.ofInt (-5))"},
		{"i", "Max + 1", "int(8)", "(8 : Int64)"},
		{"i", "-1 << 63", "int(-9223372036854775808)", "(Int64.ofInt (-9223372036854775808))"},
		{"i8", "127", "int8(127)", "(127 : Int8)"},
		{"u", "18446744073709551615", "uint64(18446744073709551615)", "(18446744073709551615 : UInt64)"},
		{"s", `"a\n"`, `"a\n"`, "(GoString.ofList [97, 10])"},
		{"b", "true", "true", "true"},
		{"k", "3", "Kind(uint8(3))", "(3 : UInt8)"},
		{"k", "Kind(2)", "Kind(uint8(2))", "(2 : UInt8)"},
		{"pt", `Pt{Y: 2}`, `Pt{X: int(0), Y: int(2), Name: ""}`, "({ X := (0 : Int64), Y := (2 : Int64), Name := (GoString.ofList []) } : Pt)"},
		{"pt", `Pt{1, 2, "a"}`, `Pt{X: int(1), Y: int(2), Name: "a"}`, ""},
		{"xs", "[]int{1, -2}", "[]int{int(1), int(-2)}", "(Slice.ofList [(1 : Int64), (Int64.ofInt (-2))] : (Slice Int64))"},
		{"xs", "nil", "[]int{}", "(Slice.ofList [] : (Slice Int64))"},
		{"ks", "[]Kind{1}", "[]Kind{Kind(uint8(1))}", ""},
		{"pts", "[]Pt{{X: 1}}", `[]Pt{Pt{X: int(1), Y: int(0), Name: ""}}`, ""},
		{"m", `map[string]int{"a": 1}`, `map[string]int{"a": int(1)}`, "(GoMap.ofList [((GoString.ofList [97]), (1 : Int64))] : (GoMap GoString Int64))"},
		{"bs", `[]byte("ab")`, `[]byte("ab")`, "(Slice.ofList [97, 98] : (Slice UInt8))"},
		{"a", "[3]int{1}", "[3]int{int(1), int(0), int(0)}", ""},
		{"f", "0.5", "math.Float64frombits(0x3fe0000000000000)", "(Float.ofBits 0x3fe0000000000000)"},
		{"e", "nil", "error(nil)", "(none : Option Go2Lean.Err)"},
	} {
		v, err := literal(pkg, tc.lit, typ(tc.field))
		if err != nil {
			t.Errorf("%s as %s: %v", tc.lit, tc.field, err)
			continue
		}
		if v.goLit != tc.goLit || (tc.leanLit != "" && v.leanLit != tc.leanLit) {
			t.Errorf("%s as %s = %s and %s, want %s and %s", tc.lit, tc.field, v.goLit, v.leanLit, tc.goLit, tc.leanLit)
		}
	}
	for _, tc := range []struct{ field, lit, err string }{
		{"i", "1 +", "is not a Go expression"},
		{"i", "1.5", "1.5 is not an integer"},
		{"i8", "128", "128 overflows int8"},
		{"u", "-1", "-1 overflows uint64"},
		{"i", `"a"`, "has type untyped string, not int"},
		{"s", "abc", `undefined: abc (a string literal has quotes`},
		{"k", "int(3)", "has type int, not Kind"},
		{"xs", "[]int{0: 1}", "an element with an index"},
		{"i", "len(\"ab\")", ""},
		{"xs", "append([]int{}, 1)", "is not a literal that go2lean refute can read"},
		{"pp", "nil", ""},
		{"pp", "1", "not *Pt"},
	} {
		_, err := literal(pkg, tc.lit, typ(tc.field))
		if tc.err == "" {
			if err != nil {
				t.Errorf("%s as %s: %v", tc.lit, tc.field, err)
			}
			continue
		}
		if err == nil || !strings.Contains(err.Error(), tc.err) {
			t.Errorf("%s as %s: error %v, want %q", tc.lit, tc.field, err, tc.err)
		}
	}
}
