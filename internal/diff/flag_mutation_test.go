package diff

import (
	"flag"
	"fmt"
	"io"
	"path/filepath"
	"strings"
	"testing"
)

// TestFlagMutation compares the Std registration, Parse and reader APIs with flag.FlagSet.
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

def setup : GoM FlagSet := do
  let some fs ← Std.flagNewFlagSet (.ofString "cli") | throw (.panic "nil set")
  let (v, fs) ← Std.flagMutBoolVar fs (.ofString "v") false default
  let (n, fs) ← Std.flagMutIntVar fs (.ofString "n") (-7) (.ofString "number")
  let (s, fs) ← Std.flagMutStringVar fs (.ofString "s") (.ofString "default") default
  let (h, fs) ← Std.flagMutBoolVar fs (.ofString "h") false default
  unless !v && !h && n == -7 && s == .ofString "default" do
    throw (.panic "wrong initial assignment")
  return fs

def check (first argv : Slice GoString) (ok help v h : Bool) (n : Int64)
    (s : GoString) (count nargs : Int64) (args : List GoString) : GoM Bool := do
  let fs ← setup
  let (_, fs) ← Std.flagMutParse fs first
  let (err, fs) ← Std.flagMutParse fs argv
  let parsed ← Std.flagSetParsed fs
  let actual ← Std.flagSetNFlag fs
  let remaining ← Std.flagSetNArg fs
  let rest ← Std.flagSetArgs fs
  let info ← Std.flagSetLookup fs (.ofString "n")
  return err.isNone == ok && Err.isSentinel err "flag.ErrHelp" == help &&
    errorsIs err Std.flagErrHelp == help &&
    parsed && actual == count && remaining == nargs && rest.data.toList == args &&
    Std.flagMutBool fs (.ofString "v") (!v) == v &&
    Std.flagMutBool fs (.ofString "h") (!h) == h &&
    Std.flagMutInt fs (.ofString "n") (n + 1) == n &&
    Std.flagMutString fs (.ofString "s") (.ofString "missing") == s &&
    Std.flagMutInt fs (.ofString "absent") 42 == 42 &&
    info == some ⟨.ofString "n", .ofString "number", .ofString "-7"⟩

def accepts (name : String) : Bool :=
  match setup.bind (fun fs => Std.flagMutBoolVar fs (.ofString name) true default) with
  | .error _ => false
  | .ok (v, fs) => v && Std.flagMutBool fs (.ofString name) false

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
		err := fs.Parse(tc.argv)
		fmt.Fprintf(&src, `  let .ok true := check (.ofList %s) (.ofList %s) %t %t %t %t (%d) %s %d %d %s
    | throw (IO.userError "flag case %d")
`, list(tc.first), list(tc.argv), err == nil, err == flag.ErrHelp, v, h, n,
			stringValue(s).leanLit, fs.NFlag(), fs.NArg(), list(fs.Args()), i)
	}
	src.WriteString("  pure ()\n")
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
