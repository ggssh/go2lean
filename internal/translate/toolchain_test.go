package translate

import (
	"os"
	"regexp"
	"strings"
	"testing"
)

// TestTargetMatchesTables: the target in toolchain.go is the version of the
// tables of the copy of unicode (std/unicode/tables.go), and the documents
// that state it say the same.
func TestTargetMatchesTables(t *testing.T) {
	src, err := os.ReadFile("../../std/unicode/tables.go")
	if err != nil {
		t.Fatal(err)
	}
	m := regexp.MustCompile(`const tablesVersion = "([^"]+)"`).FindSubmatch(src)
	if m == nil || string(m[1]) != TargetUnicode {
		t.Fatalf("tablesVersion is %s, TargetUnicode is %s: change both, and the docs", m, TargetUnicode)
	}
	for _, f := range []string{"../../docs/trust.md", "../../docs/subset.md"} {
		b, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, want := range []string{"Go " + TargetGo, "Unicode " + TargetUnicode} {
			if !strings.Contains(string(b), want) {
				t.Errorf("%s does not say %q", f, want)
			}
		}
	}
}

func TestUnicodeUses(t *testing.T) {
	gen := "x := Std.stringsToLower s\ny := Go2Lean.Unicode.IsPrint r\nz := Std.strconvQuoteRune r\nw := Std.stringsToLower t\nq := Std.stringsIndex a b"
	got := strings.Join(UnicodeUses(gen), " ")
	want := "Std.strconvQuoteRune Std.stringsToLower Unicode.IsPrint"
	if got != want {
		t.Fatalf("got %q, want %q", got, want)
	}
	if len(UnicodeUses("Std.stringsIndex a b")) != 0 || AssumptionNote(nil) != "" {
		t.Fatal("a model that reads no tables has no assumption")
	}
	if !strings.Contains(AssumptionNote([]string{"x"}), TargetUnicode) {
		t.Fatal("the note names the version")
	}
}

func TestToolchainMatches(t *testing.T) {
	if (Toolchain{Unicode: ""}).Matches() || (Toolchain{Unicode: "15.0.0"}).Matches() || !(Toolchain{Unicode: TargetUnicode}).Matches() {
		t.Fatal("Matches compares with the target; unknown is not a match")
	}
	if tc := FindToolchain("."); tc.Go == "" || tc.Unicode == "" {
		t.Fatalf("the go command gives %+v", tc)
	}
}

// TestInventoryUnicodeModelsListed: each model that the library inventory
// (cmd/stdinventory/status.tsv) marks as an assumption about Unicode 17 or
// Go 1.24 is in unicodeUseRE, so that check and run-diff say so.
func TestInventoryUnicodeModelsListed(t *testing.T) {
	src, err := os.ReadFile("../../cmd/stdinventory/status.tsv")
	if err != nil {
		t.Skip("no inventory:", err)
	}
	n := 0
	for _, l := range strings.Split(string(src), "\n") {
		f := strings.Split(l, "\t")
		if len(f) < 5 || f[2] != "assumption" || !(strings.Contains(f[4], "Unicode") || strings.Contains(f[4], "Go 1.24")) {
			continue
		}
		file, sym, _ := strings.Cut(f[3], ":")
		if strings.HasPrefix(file, "Gen/") {
			continue // the translated unicode package: found as Go2Lean.Unicode.*
		}
		n++
		if len(UnicodeUses("Std."+sym)) == 0 {
			t.Errorf("%s (%s) depends on the Unicode tables and is not in unicodeUseRE", f[0], sym)
		}
	}
	if n == 0 {
		t.Error("no Unicode model in the inventory: did its format change?")
	}
}

// TestDynamicRegexpIsUnicodeSensitive: regexp.Compile of a pattern that is
// not a constant is parsed by the model, with the Unicode 17 tables (\p{C}
// on U+0378 differs between Go 1.24 and 1.27), so it gets the note (#561).
func TestDynamicRegexpIsUnicodeSensitive(t *testing.T) {
	res, err := Dir("testdata/dynregexp", Options{})
	if err != nil {
		t.Fatal(err)
	}
	if strings.Join(res.Unicode, " ") != "Std.regexpCompile" {
		t.Fatalf("Unicode = %v", res.Unicode)
	}
	if !strings.Contains(res.Gen, "-- Unicode: this model assumes the Unicode "+TargetUnicode) {
		t.Fatalf("no note in the generated file:\n%s", res.Gen[:300])
	}
}
