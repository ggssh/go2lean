package diff

import (
	"flag"
	"fmt"
	"math"
	"path/filepath"
	"strings"
	"testing"
)

// TestFlagSetSnapshot checks read-only observations against Go before
// registration and after parsing. The Lean input snapshots are explicit,
// independent of the getters under test.
func TestFlagSetSnapshot(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.FlagSet
open Go2Lean

def fresh : FlagSet := { name := GoString.ofList [99, 108, 105] }

example : Std.flagNewFlagSet fresh.name = .ok (some fresh) := rfl

-- Args are [0xff, "", "-x"]. Only "x" was set, then its Name changed to "z".
def parsed : FlagSet := {
  fresh with
  parsed := true
  args := Slice.ofList [GoString.ofList [255], default, GoString.ofList [45, 120]]
  actual := Slice.ofList [GoString.ofList [120]]
  registered := Slice.ofList [
    (GoString.ofList [120], ⟨GoString.ofList [122], GoString.ofList [88], GoString.ofList [49]⟩),
    (GoString.ofList [121], ⟨GoString.ofList [121], default, GoString.ofList [50]⟩)]
}
`)
	literal := func(s string) string {
		return "GoString.ofList " + strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ")
	}
	check := func(expr, result string) {
		fmt.Fprintf(&src, "example : %s = .ok (%s) := rfl\n", expr, result)
	}
	arg := func(fs *flag.FlagSet, receiver string, i int) {
		expr := fmt.Sprintf("Std.flagSetArg %s (%d)", receiver, i)
		defer func() {
			if r := recover(); r != nil {
				msg := strings.TrimPrefix(fmt.Sprint(r), "runtime error: ")
				fmt.Fprintf(&src, "example : %s = .error (.panic %q) := rfl\n", expr, msg)
			}
		}()
		check(expr, literal(fs.Arg(i)))
	}
	fs := flag.NewFlagSet("cli", flag.ContinueOnError)
	observe := func(name string) {
		check("Std.flagSetName "+name, literal(fs.Name()))
		check("Std.flagSetParsed "+name, fmt.Sprint(fs.Parsed()))
		check("Std.flagSetNFlag "+name, fmt.Sprint(fs.NFlag()))
		check("Std.flagSetNArg "+name, fmt.Sprint(fs.NArg()))
		var args []string
		for _, a := range fs.Args() {
			args = append(args, literal(a))
		}
		check("Std.flagSetArgs "+name, "Slice.ofList ["+strings.Join(args, ", ")+"]")
		for _, key := range []string{"x", "y", "z"} {
			result := "none"
			if f := fs.Lookup(key); f != nil {
				result = fmt.Sprintf("some ⟨%s, %s, %s⟩", literal(f.Name), literal(f.Usage), literal(f.DefValue))
			}
			check("Std.flagSetLookup "+name+" ("+literal(key)+")", result)
		}
		for _, i := range []int{-1, 0, 1, 2, 3, math.MaxInt} {
			arg(fs, "(some "+name+")", i)
		}
	}
	observe("fresh")
	fs.Int("x", 1, "X")
	fs.Int("y", 2, "")
	if err := fs.Parse([]string{"-x=5", "-x=6", "--", "\xff", "", "-x"}); err != nil {
		t.Fatal(err)
	}
	// Changing the public field does not change the registration key.
	fs.Lookup("x").Name = "z"
	observe("parsed")
	arg(nil, "none", -1)
	arg(nil, "none", 0)
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("flag set snapshot: %v\n%s", err, out)
	}
}
