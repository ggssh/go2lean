package diff

import (
	"flag"
	"fmt"
	"io"
	"path/filepath"
	"strings"
	"testing"
)

// TestFlagMutation compares the isolated model directly with flag.FlagSet.
// Translator dispatch additionally needs to enforce ownership of destinations.
func TestFlagMutation(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.FlagMutation
open Go2Lean

def setup : GoM FlagMutation := do
  let fs := FlagMutation.new (.ofString "cli")
  let fs ← fs.register (.ofString "v") (.bool false) default
  let fs ← fs.register (.ofString "n") (.int (-7)) (.ofString "number")
  let fs ← fs.register (.ofString "s") (.str (.ofString "default")) default
  fs.register (.ofString "h") (.bool false) default

def check (first argv : Slice GoString) (err : FlagStatus) (v h : Bool) (n : Int64)
    (s : GoString) (count : Int64) (args : List GoString) : Bool :=
  match setup.bind (fun fs => (fs.parse first).bind (fun p => p.2.parse argv)) with
  | .error _ => false
  | .ok (status, fs) =>
    status == err && fs.view.parsed && fs.view.actual.len == count &&
    fs.view.args.data.toList == args &&
    fs.get (.ofString "v") == some (.bool v) &&
    fs.get (.ofString "h") == some (.bool h) &&
    fs.get (.ofString "n") == some (.int n) &&
    fs.get (.ofString "s") == some (.str s) &&
    Std.flagLookup fs.view (.ofString "n") ==
      some ⟨.ofString "n", .ofString "number", .ofString "-7"⟩

def accepts (name : String) : Bool :=
  match setup.bind (fun fs => fs.register (.ofString name) (.bool true) default) with
  | .error _ => false
  | .ok fs => fs.get (.ofString name) == some (.bool true)

def main : IO Unit := do
  unless accepts "" && !(accepts "v") && !(accepts "-v") && !(accepts "x=y") do
    throw (IO.userError "flag registration")

`)
	list := func(ss []string) string {
		lits := make([]string, len(ss))
		for i, s := range ss {
			lits[i] = stringValue(s).leanLit
		}
		return "[" + strings.Join(lits, ", ") + "]"
	}
	for i, tc := range []struct{ first, argv []string }{
		{nil, nil},
		{nil, []string{"-", "-v"}},
		{nil, []string{"--", "-v"}},
		{nil, []string{"---v", "end"}},
		{nil, []string{"-=bad", "end"}},
		{nil, []string{"--help", "end"}},
		{nil, []string{"-h", "-unknown=1", "end"}},
		{nil, []string{"-v", "false", "-n=2"}},
		{nil, []string{"-v=true", "-v=F", "-n", "0xff", "--s=a=b"}},
		{nil, []string{"-s", "--", "-n", "-42"}},
		{nil, []string{"-s=\xff", "-v", "-n"}},
		{nil, []string{"-n=9223372036854775808", "next"}},
		{nil, []string{"-n", "-9223372036854775809"}},
		{nil, []string{"-n", "-v", "next"}},
		{nil, []string{"-n=08", "next"}},
		{[]string{"-v", "-n=2", "old"}, []string{"-v=bad", "new"}},
		{[]string{"-s=a", "-n=2"}, []string{"-s=", "-n=invalid", "new"}},
		{[]string{"-n=oops"}, []string{"-n=0b1_0", "-n=3"}},
	} {
		fs := flag.NewFlagSet("cli", flag.ContinueOnError)
		fs.SetOutput(io.Discard)
		var v, h bool
		var n int
		var s string
		fs.BoolVar(&v, "v", false, "")
		fs.IntVar(&n, "n", -7, "number")
		fs.StringVar(&s, "s", "default", "")
		fs.BoolVar(&h, "h", false, "")
		_ = fs.Parse(tc.first)
		status := ".failed"
		switch fs.Parse(tc.argv) {
		case nil:
			status = ".ok"
		case flag.ErrHelp:
			status = ".help"
		}
		fmt.Fprintf(&src, `  unless check (.ofList %s) (.ofList %s) %s %t %t (%d) %s %d %s do
    throw (IO.userError "flag case %d")
`, list(tc.first), list(tc.argv), status, v, h, n, stringValue(s).leanLit, fs.NFlag(), list(fs.Args()), i)
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
