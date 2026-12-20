package diff

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestFilepathAbs(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("Unix filepath model")
	}
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.FilepathAbs
open Go2Lean
example (p wd : GoString) (e : Err) :
    Std.absFrom p wd (some e) = pure (default, some e) := rfl

`)
	str := func(s string) string {
		return "(GoString.ofList " + strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ") + ")"
	}
	for _, p := range []string{"", ".", "..", "a//b/../c", ".././..", "a\\b", "hi\xff", "λ/δ", "/", "///", "/..", "/a/b/../../c", "/.hidden/./a"} {
		want, err := filepath.Abs(p)
		if err != nil {
			t.Fatal(err)
		}
		if filepath.IsAbs(p) {
			fmt.Fprintf(&src, "example : (Std.filepathAbs %s).run {tick := 7} = .ok ((%s, none), {tick := 7}) := by rfl\n", str(p), str(want))
		} else {
			fmt.Fprintf(&src, "example : Std.absFrom %s %s none = pure (%s, none) := by rfl\n", str(p), str(cwd), str(want))
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("filepath.Abs: %v\n%s", err, out)
	}
}
