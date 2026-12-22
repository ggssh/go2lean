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
