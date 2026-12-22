package leanmatrix

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestLiveReflectLocalFields(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	src := `package reflectfields
import "reflect"
type setting struct{ N int8; hidden int64; Other string }
func Observe(x int64) (int64,int64,bool,bool,bool,bool,bool,string) {
 s:=setting{N:1, Other:"keep"}
 left:=reflect.ValueOf(&s).Elem().Field(0)
 right:=reflect.ValueOf(&s).Elem().Field(0)
 private:=reflect.ValueOf(&s).Elem().Field(1)
 left.SetInt(x)
 before:=right.Int()
 s.N=5
 after:=left.Int()
 canAddr:=private.CanAddr()
 canSet:=private.CanSet()
 canInterface:=private.CanInterface()
 var p *int
 nilPointer:=reflect.ValueOf(p).IsNil()
 pointerValid:=reflect.Indirect(reflect.ValueOf(p)).IsValid()
 return before,after,canAddr,canSet,canInterface,nilPointer,pointerValid,s.Other
}
`
	r, err := translate.Sources(map[string][]byte{"field.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var lean strings.Builder
	lean.WriteString(r.Gen)
	lean.WriteString(`
open Go2Lean
def fieldAgrees (x old next : Int64) (addr set iface nilPtr valid : Bool) : Bool :=
  match reflectfields.Observe x with
  | .ok (a,b,c,d,e,f,g,h) => (a,b,c,d,e,f,g,h) ==
    (old,next,addr,set,iface,nilPtr,valid,GoString.ofString "keep")
  | _ => false
`)
	type setting struct {
		N      int8
		hidden int64
		Other  string
	}
	for _, n := range []int64{-129, -128, -1, 0, 127, 128, 257} {
		v := setting{N: 1, Other: "keep"}
		a := reflect.ValueOf(&v).Elem().Field(0)
		b := reflect.ValueOf(&v).Elem().Field(0)
		h := reflect.ValueOf(&v).Elem().Field(1)
		a.SetInt(n)
		before := b.Int()
		v.N = 5
		var p *int
		fmt.Fprintf(&lean, "#guard fieldAgrees (%d) (%d) (%d) %t %t %t %t %t\n",
			n, before, a.Int(), h.CanAddr(), h.CanSet(), h.CanInterface(), reflect.ValueOf(p).IsNil(), reflect.Indirect(reflect.ValueOf(p)).IsValid())
	}
	file := filepath.Join(t.TempDir(), "fields.lean")
	if err := os.WriteFile(file, []byte(lean.String()), 0o600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Go/Lean field comparison: %v\n%s", err, out)
	}
}
