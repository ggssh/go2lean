package diff

import (
	"fmt"
	"math/rand"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// Exercise the parser and matcher directly, independently of whether the
// translator permits each pattern in a call to regexp.MustCompile.
func TestRegexpPOSIXClasses(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Regexp
open Go2Lean

def check (pattern input : GoString) : IO Unit := do
  match Std.regexpCompile pattern with
  | .ok (none, some _) => IO.println "invalid"
  | .ok (some re, none) =>
    let .ok rows := Std.regexpFindAllStringIndex (some re) input (-1)
      | throw (IO.userError "index search panicked")
    IO.println (rows.data.toList.flatMap fun row => row.data.toList.map Int64.toInt)
  | _ => throw (IO.userError "unexpected compile result")

def main : IO Unit := do
`)
	// Include every ASCII byte, non-ASCII letters and digits, malformed UTF-8
	// and deterministic random bytes to check negation and byte offsets.
	b := make([]byte, 128)
	for i := range b {
		b[i] = byte(i)
	}
	extra := make([]byte, 32)
	rand.New(rand.NewSource(540)).Read(extra)
	input := string(b) + "ñ١中\u00a0\ufffd\xff" + string(extra)
	fmt.Fprintf(&src, "  let input := %s\n", stringValue(input).leanLit)
	var patterns []string
	for _, name := range strings.Fields("alnum alpha ascii blank cntrl digit graph lower print punct space upper word xdigit") {
		for _, form := range []string{"[[:%s:]]+", "[[:^%s:]]+", "[^[:^%s:]]+"} {
			patterns = append(patterns, fmt.Sprintf(form, name))
		}
	}
	patterns = append(patterns,
		`[[:lower:][:upper:]0-9_-]+`, `[[:^digit:]0]`, `[^[:blank:]\d]`, `[[:alpha:]\S]`,
		`[[:digit:]{1001}]`, `([[:alpha:]]{100}){11}`, `[[:alpha:]]{1,3}`,
		`[[:bad:]]`, `[[:Alpha:]]`, `[[::]]`, `[[:^:]]`, `[[:alpha]`, `[[:alpha:]`, `[:alpha:]`,
	)
	want := make([]string, len(patterns))
	for i, pattern := range patterns {
		fmt.Fprintf(&src, "  check %s input\n", stringValue(pattern).leanLit)
		re, err := regexp.Compile(pattern)
		if err != nil {
			want[i] = "invalid"
			continue
		}
		var offsets []int
		for _, pair := range re.FindAllStringIndex(input, -1) {
			offsets = append(offsets, pair...)
		}
		want[i] = strings.ReplaceAll(fmt.Sprint(offsets), " ", ", ")
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSpace(out), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d lines, want %d\n%s", len(got), len(want), out)
	}
	for i, pattern := range patterns {
		if got[i] != want[i] {
			t.Errorf("%q: Go %s, Lean %s", pattern, want[i], got[i])
		}
	}
}
