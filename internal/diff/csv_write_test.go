package diff

import (
	"bytes"
	"encoding/csv"
	"fmt"
	"math/rand"
	"strings"
	"testing"
)

// Compare the full flushed buffer. pflag's writeAsCSV then removes the last LF.
func TestCSVWrite(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	records := [][]string{
		nil, {""}, {"", ""}, {"a", "", "b", ""},
		{"a,b", "a\"b", "\n", "\r", "a\r\nb", "a\nb\n"},
		{"\\.", "\\.x", "x\\.", "\\", " "},
		{"\u0085x", "\u00a0", "\u1680", "\u2007", "\u2028", "\u2029", "\u202f", "\u205f", "\u3000"},
		{"a b", "b\t", "x\u2001", "\u200b", "\ufeff", "😀"},
		{"\xff", "\xc2", "\xe2\x80", "\xff \x00", "\xff,\"\xfe", "\xed\xa0\x80"},
	}
	rng := rand.New(rand.NewSource(605))
	for range 32 {
		record := make([]string, rng.Intn(6))
		for j := range record {
			b := make([]byte, rng.Intn(20))
			rng.Read(b)
			record[j] = string(b)
		}
		records = append(records, record)
	}

	var src strings.Builder
	src.WriteString(`import Go2Lean.CsvWrite
open Go2Lean Std.WP
set_option experimental.vcgen true

example (fields : Slice GoString) :
    ⦃ 2 * Strings.sizes fields.data.toList + 3 * fields.size + 1 < 2 ^ 63 ⦄ Std.csvWrite fields
    ⦃ fun out => (Strings.trimSuffix out (GoString.ofList [10])).data.toList =
        Csv.writeBody fields.data.toList ⦄ := by
  vcgen
  all_goals simp_all

def check (i : Nat) (fields : Slice GoString) : IO Unit := do
  let .ok out := Std.csvWrite fields | throw (IO.userError "write")
  IO.println s!"RESULT {i} {out.data.toList}"

def main : IO Unit := do
`)
	var want []string
	add := func(fields []string, literal string) {
		var b bytes.Buffer
		w := csv.NewWriter(&b)
		if err := w.Write(fields); err != nil {
			t.Fatal(err)
		}
		w.Flush()
		if err := w.Error(); err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&src, "  check %d (Slice.ofList %s)\n", len(want), literal)
		want = append(want, strings.ReplaceAll(fmt.Sprint(b.Bytes()), " ", ", "))
	}
	for _, fields := range records {
		var parts []string
		for _, field := range fields {
			parts = append(parts, stringValue(field).leanLit)
		}
		add(fields, "["+strings.Join(parts, ", ")+"]")
	}
	// A record larger than the default bufio buffer has writes before Flush.
	add([]string{strings.Repeat("\"", 2048)}, "[GoString.ofBytes (List.replicate 2048 34)]")
	got, _, err := runLean(lean, src.String())
	if err != nil {
		t.Fatal(err)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("record %d: Go %s, Lean %s", i, w, got[i])
		}
	}
}
