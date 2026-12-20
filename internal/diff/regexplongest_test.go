package diff

import (
	"fmt"
	"math/rand"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// Compare the library directly. Longest changes the receiver in Go, and
// regexpLongest returns its new value for the caller to write back in Lean.
func TestRegexpLongest(t *testing.T) {
	t.Parallel()
	dir, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Regexp
open Go2Lean

def observe (r : Option Regexp) (s : GoString) : GoM (List Int64 × List (List Int64) × List UInt8) := do
  let first ← Std.regexpFindStringSubmatchIndex r s
  let all ← Std.regexpFindAllStringSubmatchIndex r s (-1)
  let repl ← Std.regexpReplaceAllString r s (GoString.ofString "<$0:$1:$2>")
  return (first.data.toList, all.data.toList.map (·.data.toList), repl.data.toList)

def check (pat input : GoString) : IO Unit := do
  let .ok before := Std.regexpMustCompile pat | throw (IO.userError "compile")
  let .ok after := Std.regexpLongest before | throw (IO.userError "Longest")
  let .ok twice := Std.regexpLongest after | throw (IO.userError "second Longest")
  unless twice = after do throw (IO.userError "not idempotent")
  for r in [before, after] do
    let .ok out := observe r input | throw (IO.userError "search")
    IO.println out

def checkLarge (pat : GoString) : IO Unit := do
  let .ok before := Std.regexpMustCompile pat | throw (IO.userError "compile")
  let .ok after := Std.regexpLongest before | throw (IO.userError "Longest")
  let input := GoString.ofBytes (List.replicate 4096 97 ++ [98])
  let .ok out := Std.regexpFindStringSubmatchIndex after input | throw (IO.userError "search")
  IO.println out.data.toList

def main : IO Unit := do
  let .error (.panic _) := Std.regexpLongest none | throw (IO.userError "nil receiver")
`)
	var want, labels []string
	list := func(v any) string { return strings.ReplaceAll(fmt.Sprint(v), " ", ", ") }
	add := func(pat, input, literal string) {
		fmt.Fprintf(&src, "  check %s %s\n", stringValue(pat).leanLit, literal)
		re := regexp.MustCompile(pat)
		for _, longest := range []bool{false, true} {
			if longest {
				re.Longest()
			}
			var rows []string
			for _, row := range re.FindAllStringSubmatchIndex(input, -1) {
				rows = append(rows, list(row))
			}
			want = append(want, fmt.Sprintf("(%s, ([%s], %s))", list(re.FindStringSubmatchIndex(input)),
				strings.Join(rows, ", "), list([]byte(re.ReplaceAllString(input, "<$0:$1:$2>")))))
			labels = append(labels, fmt.Sprintf("%q on %q, longest=%t", pat, input, longest))
		}
	}
	rng := rand.New(rand.NewSource(544))
	for _, pat := range []string{
		"a|aaaa", "a|bbbb", "(a|aa)(a?)", "(aa|a)(a?)", "(a+?)(a*)", "(a*)(a*?)",
		"(a??)(a?)", "(a|aa)+?", "(a{1,3}?)(a?)", "(a|ab)b", "(|a)", "^|a+", "a*?", "(a?)*", "(a*?)*",
		"(é|éa)", "(.|..)", "(a)|(aa)", "(a)|((a))",
	} {
		for _, input := range []string{"", "a", "aaaa", "abbbb", "aabb", "xaaaaa!aa", "éa\xffa", "a\x00a"} {
			add(pat, input, stringValue(input).leanLit)
		}
		for range 3 {
			b := make([]byte, rng.Intn(9))
			for i := range b {
				b[i] = "aabbx\xff"[rng.Intn(6)]
			}
			add(pat, string(b), stringValue(string(b)).leanLit)
		}
	}
	add("(a+?)(b?)", strings.Repeat("a", 256)+"b", "(GoString.ofBytes (List.replicate 256 97 ++ [98]))")
	for _, pat := range []string{"(a|aa)+", "(a+?)(a*)", "(a*?)*", "(a|aa)*z"} {
		fmt.Fprintf(&src, "  checkLarge %s\n", stringValue(pat).leanLit)
		re := regexp.MustCompile(pat)
		re.Longest()
		want = append(want, list(re.FindStringSubmatchIndex(strings.Repeat("a", 4096)+"b")))
		labels = append(labels, pat+" on long input")
	}
	got, err := runLeanFile(dir, src.String(), true)
	if err != nil {
		t.Fatalf("Longest: %v\n%s", err, got)
	}
	lines := strings.Split(strings.TrimSpace(got), "\n")

	if len(lines) != len(want) {
		t.Fatalf("got %d rows, want %d", len(lines), len(want))
	}
	for i, w := range want {
		if lines[i] != w {
			t.Errorf("%s: Go %s, Lean %s", labels[i], w, lines[i])
		}
	}
}
