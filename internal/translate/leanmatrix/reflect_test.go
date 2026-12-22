package leanmatrix

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestClosedReflectMetadata(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	src := `package reflectclosed
import "reflect"

func pair(v reflect.Value,t reflect.Type) bool {
  return v.IsValid() && v.Type() == t
}
func Check(n int) bool {
  return pair(reflect.ValueOf(any(int8(n))),reflect.TypeOf(any(int8(0)))) &&
    !reflect.ValueOf(any(nil)).IsValid() &&
    reflect.ValueOf(any((*int)(nil))).IsValid()
}
func mustEvaluate(a [1]int,i int) int {return a[i]}
func Index(i int) bool {
 return pair(reflect.ValueOf(any(mustEvaluate([1]int{0},i))),reflect.TypeOf(0))
}
`
	res, err := translate.Sources(map[string][]byte{"input.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	checks := `
def ok (x : Go2Lean.GoM Bool) : Bool :=
  match x with | .ok b => b | .error _ => false
def panics (x : Go2Lean.GoM Bool) : Bool :=
  match x with | .error (.panic _) => true | _ => false
#guard ok (reflectclosed.Check 257)
#guard ok (reflectclosed.Index 0)
#guard panics (reflectclosed.Index 1)
`
	f := filepath.Join(t.TempDir(), "reflect.lean")
	if err := os.WriteFile(f, []byte(res.Gen+checks), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", f)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("checked metadata in Lean: %v\n%s", err, out)
	}
}

func TestClosedTypeOfComposites(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	dir := t.TempDir()
	src := `package metadata
import (
 "reflect"
 "time"
)
type Local struct { n int }
type Other struct { n int }
type F float64
var mapType = reflect.TypeOf(map[any][]any{})
var ifaceType = reflect.TypeOf(new(any)).Elem()
var structType = reflect.TypeOf(Local{})
var timeType = reflect.TypeOf(&time.Time{})
func Check() bool {
 return mapType.String() == "map[interface {}][]interface {}" &&
   mapType.Key() == ifaceType && mapType.Elem().Elem() == ifaceType &&
   ifaceType.Kind() == reflect.Interface && ifaceType.Name() == "" &&
   ifaceType.PkgPath() == "" && ifaceType.String() == "interface {}" &&
   structType != reflect.TypeOf(Other{}) &&
   reflect.TypeOf([]byte{}) == reflect.TypeOf([]uint8{}) &&
   structType.PkgPath() == "example.org/metadata" && structType.String() == "metadata.Local" &&
   structType == reflect.TypeOf((*Local)(nil)).Elem() &&
   timeType.Elem() == reflect.TypeOf(time.Time{}) && timeType.Elem().PkgPath() == "time" &&
   reflect.TypeOf(F(0)).Kind() == reflect.Float64 && reflect.TypeOf(F(0)) != reflect.TypeOf(float64(0))
}
func At(i int) reflect.Kind {
 a := [1]int{}
 return reflect.TypeOf(a[i]).Kind()
}
`
	for p, s := range map[string]string{
		"go.mod":   "module example.org/metadata\n\ngo 1.24\n",
		"input.go": src,
		"input_test.go": `package metadata
import "testing"
func TestMetadata(t *testing.T) {
 if !Check() { t.Fatal("unexpected metadata") }
 if At(0).String() != "int" { t.Fatal("unexpected indexed metadata") }
 defer func() {
  if recover() == nil { t.Fatal("missing operand panic") }
 }()
 At(1)
}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, p), []byte(s), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.Command("go", "test", "./...")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("checked metadata in Go: %v\n%s", err, out)
	}
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	leanFile := filepath.Join(dir, "closed_type_of.lean")
	check := `
#guard match metadata.Check with | .ok true => true | _ => false
#guard match metadata.At 0 with | .ok 2 => true | _ => false
#guard match metadata.At 1 with | .error (.panic _) => true | _ => false
`
	if err := os.WriteFile(leanFile, []byte(res.Gen+check), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd = exec.Command("lake", "env", "lean", leanFile)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("checked metadata in Lean: %v\n%s", err, out)
	}
}

func TestCopiedReflectScalars(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	dir := t.TempDir()
	src := `package reflectscalar
import "reflect"
type small int8
type other int8
var known = reflect.TypeOf(any(int8(9)))
func snapshot(v reflect.Value) int64 { return v.Int() }
func Copy(x int) (int64,uint64,bool,string,string,string,bool) {
 n := small(x)
 v := reflect.ValueOf(any(n))
 n++
 return snapshot(v),reflect.ValueOf(uint16(x)).Uint(),reflect.ValueOf(x!=0).Bool(),
   reflect.ValueOf("a\xff").String(),reflect.ValueOf(n).String(),v.Type().PkgPath(),
   v.Type() != reflect.TypeOf(other(1)) && known == reflect.TypeOf(int8(0))
}
func LiteralWidths() (int64,uint64) { return reflect.ValueOf(int8(7)).Int(),reflect.ValueOf(uint8(7)).Uint() }
func WrongKind() int64 { return reflect.ValueOf(true).Int() }
func PtrNil() int64 { var p *reflect.Value; return p.Int() }
func PtrValue() int64 { v:=reflect.ValueOf(int16(-4)); p:=&v; return p.Int() }
func Invalid() string { var v reflect.Value; return v.String() }
`
	for p, s := range map[string]string{"go.mod": "module example.org/reflectscalar\n\ngo 1.24\n", "input.go": src} {
		if err := os.WriteFile(filepath.Join(dir, p), []byte(s), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	checks := `
open Go2Lean
def scalarResultsAgree : Bool :=
  match reflectscalar.Copy 255 with
  | .ok (s,u,b,a,d,p,distinct) => s == -1 && u == 255 && b &&
    a == GoString.ofList [97,255] && d == GoString.ofString "<reflectscalar.small Value>" &&
    p == GoString.ofString "example.org/reflectscalar" && distinct
  | .error _ => false
#guard scalarResultsAgree
#guard match reflectscalar.LiteralWidths with | .ok (7,7) => true | _ => false
#guard match reflectscalar.PtrNil with | .error (.panic _) => true | _ => false
#guard match reflectscalar.PtrValue with | .ok (-4) => true | _ => false
#guard match reflectscalar.WrongKind with | .error (.panic _) => true | _ => false
#guard match reflectscalar.Invalid with
  | .ok s => s == GoString.ofString "<invalid Value>"
  | _ => false
`
	f := filepath.Join(dir, "scalars.lean")
	if err := os.WriteFile(f, []byte(res.Gen+checks), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", f)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("copied reflection values in Lean: %v\n%s", err, out)
	}
}
