package diff

import (
	"fmt"
	"math/rand"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestRegexpReplaceAllStringFunc tests the library directly so it covers
// callback evaluation independently of the translator's function dispatch.
func TestRegexpReplaceAllStringFunc(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.RegexpFunc
open Go2Lean

def check (pat input : GoString) : IO Unit := do
  let .ok re := Std.regexpMustCompile pat | throw (IO.userError "bad pattern")
  let .ok out := Std.regexpReplaceAllStringFunc re input (fun s =>
    pure (GoString.ofBytes ([36,49,60] ++ s.data.toList ++ [62])))
    | throw (IO.userError "replacement panicked")
  IO.println out.data.toList

def main : IO Unit := do
  let fail : GoString → GoM GoString := fun _ => throw (.panic "callback")
  let s := GoString.ofList [97]
  let .error (.panic _) := Std.regexpReplaceAllStringFunc none s pure
    | throw (IO.userError "nil regexp")
  let .ok re := Std.regexpMustCompile s | throw (IO.userError "literal")
  let .error (.panic "callback") := Std.regexpReplaceAllStringFunc re s fail
    | throw (IO.userError "lost callback panic")
  let .ok unchanged := Std.regexpReplaceAllStringFunc re default fail
    | throw (IO.userError "callback invoked without a match")
  unless unchanged.data.isEmpty do throw (IO.userError "changed empty input")
`)
	rng := rand.New(rand.NewSource(457))
	for _, pattern := range []string{"", "a*", "(a+)", "^|$", ".", "é|b", "[0-9]+"} {
		re := regexp.MustCompile(pattern)
		inputs := []string{"", "aab", "éa\xffb", "a1a22", "a\x00a"}
		for range 3 {
			b := make([]byte, rng.Intn(16))
			rng.Read(b)
			inputs = append(inputs, string(b))
		}
		for _, input := range inputs {
			fmt.Fprintf(&src, "  check %s %s\n", stringValue(pattern).leanLit, stringValue(input).leanLit)
			got := re.ReplaceAllStringFunc(input, func(s string) string { return "$1<" + s + ">" })
			fmt.Fprintln(&want, strings.ReplaceAll(fmt.Sprint([]byte(got)), " ", ", "))
		}
	}
	got, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	if got != want.String() {
		t.Errorf("regexp callback replacement differs\nGo:\n%sLean:\n%s", want.String(), got)
	}
}
