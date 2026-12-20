package diff

import (
	"fmt"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
	"unicode"
	"unicode/utf8"
)

// TestRegexpUnicodeTables checks the full token parser, including its
// unconsumed suffix, against regexp on code points shared across toolchains.
// Go 1.27 also accepts long category aliases, Assigned and ASCII.
func TestRegexpUnicodeTables(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.RegexpUnicode
open Go2Lean.Re

def classBits (token : String) (fold : Bool) (runes : List Nat) : String :=
  match parseUnicodeClass (token ++ "]!").toUTF8.toList fold with
  | .ok (some (ranges, neg, [93, 33])) =>
    String.ofList (runes.map fun r =>
      if (ranges.any fun (lo, hi) => lo ≤ r && r ≤ hi) != neg then '1' else '0')
  | _ => "invalid"

-- Unicode 17 additions and Go 1.27 spelling rules, even on an older host.
#guard classBits "\\p{Beria_Erfe}" false [0x16ea0, 0x16eb9, 0x16ebb] == "101"
#guard classBits "\\p{C}" false [65, 0x378, 0x10ffff] == "011"
#guard classBits "\\p{assigned}" false [65, 0x378, 0x16ea0] == "101"
#guard classBits "\\P{^Unassigned}" false [65, 0x378, 0x16ea0] == "010"
#guard classBits "\\p{As_c-ii}" true [0, 127, 128, 0x17f, 0x212a] == "11011"
#guard classBits "\\p{upperCASE leTter}" false [65, 97, 0x391] == "101"
#guard classBits "\\p{LC}" false [65, 97, 48] == "110"

-- An unknown valid rune and an invalid UTF-8 sequence have different errors.
def diagnostic (bs : List UInt8) : List UInt8 :=
  match parseUnicodeClass (92 :: 112 :: bs) false with
  | .error msg => msg
  | _ => []
#guard diagnostic [0xc3, 0xa9] == "invalid character class range".toUTF8.toList
#guard diagnostic [0xff] == "invalid UTF-8".toUTF8.toList
#guard diagnostic [123, 0xe0, 125] == "invalid UTF-8".toUTF8.toList

def main : IO Unit := do
`)
	var names []string
	for name := range unicode.Categories {
		names = append(names, name)
	}
	for name := range unicode.Scripts {
		names = append(names, name)
	}
	sort.Strings(names)
	names = append(names, "Any", "^Han", "^Lu", "Not_A_Class", "White_Space")
	if _, err := regexp.Compile(`\p{Assigned}`); err == nil {
		names = append(names, "Assigned", "Lower-CaSe letter", "Ascii", "cntrl", "Old Italic", "digit", "PUNCT")
	}
	runes := []rune{0, ' ', '!', '$', '0', 'K', 'Z', 'k', 'µ', 'ſ', 'K', 'Ω', 'ω', 'Μ', 'Ж', '٣', 'न', '中', 0x345, 0x301, 0x2028, 0x3000, 0xe000, 0xfffd, 0x10400, 0x1f642}
	// Earlier versions exclude unassigned code points from C. Keep
	// the pinned assertion above on those versions.
	if unicode.Is(unicode.C, 0x378) {
		runes = append(runes, 0x378, 0x10ffff)
	}
	fmt.Fprintf(&src, "  let runes : List Nat := %s\n", strings.ReplaceAll(fmt.Sprint(runes), " ", ", "))
	src.WriteString("  let cases : List (String × Bool × Nat) := [\n")
	var want []string
	for i, name := range names {
		token := `\p{` + name + `}`
		if i%2 != 0 {
			token = `\P{` + name + `}`
		}
		fold := i%3 == 1 || name == "Greek" || name == "Lu" || name == "Ascii"
		// Include a witness from each table. Surrogates cannot
		// occur in the decoded input of Go's matcher.
		table := unicode.Scripts[name]
		if table == nil {
			table = unicode.Categories[name]
		}
		var witness rune
		if table != nil && len(table.R16) > 0 {
			witness = rune(table.R16[0].Lo)
		} else if table != nil && len(table.R32) > 0 {
			witness = rune(table.R32[0].Lo)
		}
		if !utf8.ValidRune(witness) {
			witness = utf8.RuneError
		}
		if i > 0 {
			src.WriteString(",\n")
		}
		fmt.Fprintf(&src, "    (%q, %t, %d)", token, fold, witness)
		pattern := token
		if fold {
			pattern = "(?i)" + token
		}
		re, err := regexp.Compile(pattern)
		if err != nil {
			want = append(want, "invalid")
			continue
		}
		var bits strings.Builder
		for _, r := range append(runes, witness) {
			if re.MatchString(string(r)) {
				bits.WriteByte('1')
			} else {
				bits.WriteByte('0')
			}
		}
		want = append(want, bits.String())
	}
	src.WriteString(`]
  for (token, fold, witness) in cases do
    IO.println (classBits token fold (runes ++ [witness]))
`)
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSpace(out), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d lines, want %d\n%s", len(got), len(want), out)
	}
	for i, name := range names {
		if got[i] != want[i] {
			t.Errorf("%q: Go %s, Lean %s", name, want[i], got[i])
		}
	}
}

// TestRegexpUnicodeClasses exercises both parser entry points and checks
// the byte offsets of all matches, including malformed UTF-8 in the text.
func TestRegexpUnicodeClasses(t *testing.T) {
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
	input := "A 123\x00ΩμµſSKk٣中漢a\u0301\xff𐐀\u0378!"
	fmt.Fprintf(&src, "  let input := %s\n", stringValue(input).leanLit)
	patterns := []string{
		`\pL+`, `\PL+`, `\p{Han}`, `\P{^Han}`, `\p{^Han}`, `\p{Any}`, `\P{Any}`,
		`[\p{Greek}\p{Nd}]+`, `[^\P{Greek}]+`, `[0-9\pL[:space:]]`, `\p{Latin}{1,2}`,
		`(?i)\p{Lu}+`, `(?i)\P{Greek}`, `(?i)[^\P{Lu}]`, `(?i:[\p{Greek}\PL])`,
		`\p`, `\P`, `\p{}`, `[\p{Greek]`, `\p{White_Space}`, `[a-\p{L}]`, `\p{unknown}`,
	}
	if _, err := regexp.Compile(`\p{Assigned}`); err == nil {
		patterns = append(patterns, `\p{Assigned}`, `\p{LC}`, `\p{ascii}`, `(?i)\P{ASCII}`, `\p{Uppercase_Letter}`)
	}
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
