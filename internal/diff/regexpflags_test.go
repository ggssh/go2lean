package diff

import (
	"fmt"
	"math/rand"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// Compare acceptance and all capture offsets. Variable-width fold orbits
// make comparison of the matched byte lengths important.
func TestRegexpInlineFlags(t *testing.T) {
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
    let .ok rows := Std.regexpFindAllStringSubmatchIndex (some re) input (-1)
      | throw (IO.userError "index search panicked")
    IO.println (rows.data.toList.map fun row => row.data.toList.map Int64.toInt)
  | _ => throw (IO.userError "unexpected compile result")

def main : IO Unit := do
`)
	input := "aAbB AB ab Aa aaaa Bc BC bc ac Ac bb\nA\na\r\nb\n\nKkK Sſs σΣς ÅåÅ ßẞ İıI i 42_ é\xff\n"
	rng := rand.New(rand.NewSource(551))
	const alphabet = "aABb\nKk"
	for range 32 {
		input += string(alphabet[rng.Intn(len(alphabet))])
	}
	fmt.Fprintf(&src, "  let input := %s\n", stringValue(input).leanLit)
	patterns := []string{
		`(?i)k|s|Σ|å|ß|i`, `(?i)[a-z]+`, `(?i)[^A-Z]+`, `(?i)[[:^lower:]]+`,
		`(?i)[[:alpha:]\d]+`, `(?i)\w+`, `(?i)\W+`, `(?i)[a\W]+`,
		`(?i)\x{212a}|\x53|\101`, `(?i)(?<letter>k|σ|s)+`,
		`(?i)\p{Lu}+`, `(?i)\P{Lu}+`, `(?i)[\p{Greek}\p{Ll}]+`, `(?i)[^\P{Lu}]+`,
		`(?i:a)b`, `(?i)a(?-i)b`, `(?i:a(?-i:b))A`, `a(?i)b|k`, `(?i-s:.)`,
		`((?i)a)b`, `(?P<n>(?i)a)b`, `(?:a|(?i)b)c`, `(?i)(?-i:a)b`,
		`(?m)^a$`, `(?im)^a$`, `(?m)^(.*)$`, `(?m)\A|\z`, `(?s).+`,
		`(?ms)^(.+?)$`, `(?sm-s)^(.+)$`, `(?m:^a$)|^b`, `(?m)^|$`,
		`(?U)(a+)(a*)`, `(?U)a+?`, `(?U)a{1,3}`, `(?U)a{1,3}?`, `(?U:a+)a+`,
		`(?U)(?-U:a+)a*`, `a(?U)+`, `a*(?i)*`, `a{100}(?i){11}`, `(?i)*`,
		`(?)`, `(?ii)a`, `(?i-i)a`, `(?i-:a)`, `(?-)a`, `(?i--m)a`, `(?x)a`, `(?u:a)`,
	}
	// Each mode can be inherited, set, or cleared. Exercise the interaction
	// with group boundaries and with a second branch in the enclosing scope.
	for mask := range 16 {
		var on, off string
		for bit, flag := range "imsU" {
			if mask&(1<<bit) != 0 {
				on += string(flag)
			} else {
				off += string(flag)
			}
		}
		if off != "" {
			on += "-" + off
		}
		patterns = append(patterns, "(?"+on+")^(a)(.+)$", "(?imsU)(?"+on+":a(.+))|^b(.+)$")
	}
	want := make([]string, len(patterns))
	for i, pattern := range patterns {
		fmt.Fprintf(&src, "  check %s input\n", stringValue(pattern).leanLit)
		re, err := regexp.Compile(pattern)
		if err != nil {
			want[i] = "invalid"
			continue
		}
		want[i] = strings.ReplaceAll(fmt.Sprint(re.FindAllStringSubmatchIndex(input, -1)), " ", ", ")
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
