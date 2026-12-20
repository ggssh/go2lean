package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/examples/errs"
)

// TestFmtError checks the ordinary error helpers independently of dispatch.
// A custom Format method must never be routed through these helpers.
func TestFmtError(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.FmtError
open Go2Lean Std.WP
set_option experimental.vcgen true

structure PtrError where
  msg : GoString

instance : ErrType PtrError where
  name := "PtrError"
  fields x := [.str x.msg]
  errs _ := []
  ofFields fs _ := match fs with
    | [.str msg] => some ⟨msg⟩
    | _ => none
  ofFields_fields _ := rfl
  error x := x.msg
  unwrap _ := none

example (msg : GoString) :
    ⦃ True ⦄ Std.fmtSprintfError (toErrPtr (PtrError.mk msg)) ⦃ fun s => s = msg ⦄ := by
  vcgen
  all_goals simp_all [Fmt.errorV_toErrPtr, ErrType.error]

def check (key : GoString) (e : Option Err) (plain quoted : GoString) : Bool :=
  match Std.fmtSprintfError e,
        Std.fmtSprintfQuotedError (.ofString "key ") key (.ofString ": ") e (.ofString "!") with
  | .ok v, .ok q => v == plain && q == quoted
  | _, _ => false

def main : IO Unit := do
`)
	for i, tc := range []struct {
		key string
		err *errs.PtrError
	}{
		{"", nil},
		{"a", &errs.PtrError{}},
		{"\x00\xff\n\"\\", &errs.PtrError{Msg: "xyz\xff\x00"}},
		{"é世界", &errs.PtrError{Msg: "100% ready"}},
	} {
		var e error
		arg := "none"
		if tc.err != nil {
			e = tc.err
			arg = "(toErrPtr (PtrError.mk " + stringValue(tc.err.Msg).leanLit + "))"
		}
		fmt.Fprintf(&src, "  unless check %s %s %s %s do throw (IO.userError \"case %d\")\n",
			stringValue(tc.key).leanLit, arg, stringValue(fmt.Sprintf("%v", e)).leanLit,
			stringValue(fmt.Sprintf("key %q: %v!", tc.key, e)).leanLit, i)
	}
	if _, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatal(err)
	}
}
