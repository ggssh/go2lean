package diff

import (
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The repro of issue #660: A and B both panic in Go (the Error method of G
// divides by zero) and return in the model. B also calls fmt.Sprintf with
// %d, whose model has the placeholder sprintfOther on a branch that %d never
// takes. Both are differences: an opaque value does not explain a panic on
// one side only. The source here keeps the shape of the calls; the results
// are those that run-diff printed for the repro on main at 3423c02
// (go2lean rejects G since #657).
func TestModelUnknownNeedsReachedPlaceholder(t *testing.T) {
	src := `package p

import (
	"fmt"
	"math"
	"os"
	"strconv"
)

func A(n int) string { return "" }

func B(n int) string { return fmt.Sprintf("%d", n) }

func U(n int) string { return fmt.Sprintf("%x", n) }

func P(x float64) float64 { return math.Pow(x, 2) }

func F(s string) float64 { v, _ := strconv.ParseFloat(s, 64); return v }

func E(k string) string { return os.Getenv(k)[:1] }

func Env(i int) int {
	if i < 0 {
		return len(os.Environ())
	}
	return 1
}

func R(name string) int {
	b, err := os.ReadFile(name)
	if err != nil {
		return -1
	}
	return len(b)
}
`
	res, err := translate.Sources(map[string][]byte{"input.go": []byte(src)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	fn := map[string]translate.Func{}
	for _, f := range res.Funcs {
		fn[f.Name] = f
	}
	arg := func(s string) []value { return []value{{goLit: s, leanLit: s, show: s}} }
	calls := []call{
		{fn: fn["A"], args: arg("0")},      // 0: Go panics, Lean returns ""
		{fn: fn["B"], args: arg("0")},      // 1: Go panics, Lean returns "0"
		{fn: fn["P"], args: arg("3")},      // 2: differs, printed powValue
		{fn: fn["P"], args: arg("4")},      // 3: differs, printed nothing
		{fn: fn["F"], args: arg(`"x"`)},    // 4: differs, printed nothing: parseFloatValue is printed at each call that reaches it
		{fn: fn["F"], args: arg(`"1"`)},    // 5: Lean panics, Go returns
		{fn: fn["B"], args: arg("1")},      // 6: agrees, exact %d
		{fn: fn["P"], args: arg("5")},      // 7: agrees, printed powValue
		{fn: fn["E"], args: arg(`"HOME"`)}, // 8: Lean panics; envText has no tick
		{fn: fn["R"], args: arg(`"a"`)},    // 9: Lean panics, Go returns; read fileBytes
		{fn: fn["R"], args: arg(`"b"`)},    // 10: Go panics, Lean returns; read nothing
		{fn: fn["R"], args: arg(`"c"`)},    // 11: differs; read fileBytes
		{fn: fn["R"], args: arg(`"d"`)},    // 12: agrees; read fileBytes
		{fn: fn["R"], args: arg(`"e"`)},    // 13: Go panics, Lean returns; read fileBytes
		{fn: fn["U"], args: arg("0")},      // 14: Go panics, Lean returns an unknown text
		{fn: fn["B"], args: arg("5")},      // 15: Go 5, Lean 6: must not be hidden by sprintfOther (#674)
		{fn: fn["R"], args: arg(`"f"`)},    // 16: Lean panics, Go returns; the read is on a branch not taken
		{fn: fn["U"], args: arg("1")},      // 17: unsupported format reached its fallback
		{fn: fn["F"], args: arg(`"y"`)},    // 18: differs, printed parseFloatValue
		{fn: fn["Env"], args: arg("1")},    // 19: differs; environList is a constant, printed before the first call
	}
	goOut := map[int]string{0: "panic", 1: "panic", 2: "9.000000000000002", 3: "16.000000000000004", 4: "1", 5: "1", 6: "1", 7: "25", 8: "/", 9: "3", 10: "panic", 11: "3", 12: "0", 13: "panic", 14: "panic", 15: "5", 16: "1", 17: "1", 18: "1.5", 19: "1"}
	leanOut := map[int]string{0: "", 1: "0", 2: "9", 3: "16", 4: "0", 5: "panic", 6: "1", 7: "25", 8: "panic", 9: "panic", 10: "-1", 11: "-1", 12: "0", 13: "2", 14: unknownText, 15: "6", 16: "panic", 17: unknownText, 18: "0", 19: "2"}
	// The standard error of the Lean side: the placeholders that each call
	// printed. fileBytes is printed at each call that reads a file
	// (placeholderAt); only its first print counts for a call that agrees.
	stderr := ""
	printed := map[int][]string{2: {"powValue"}, 7: {"powValue"}, 9: {"fileBytes"}, 11: {"fileBytes"}, 12: {"fileBytes"}, 13: {"fileBytes"}, 14: {"sprintfOther"}, 17: {"sprintfOther"}, 18: {"parseFloatValue"}}
	for i := range calls {
		stderr += callMarker + strconv.Itoa(i) + "\n"
		for _, p := range printed[i] {
			stderr += placeholderLine + p + "\n"
		}
	}
	phs, inputs := placeholdersByCall(stderr, len(calls))
	if !slices.Equal(inputs[12], []string{"fileBytes"}) || len(phs[12]) != 0 {
		t.Fatalf("call 12: placeholders %v, inputs %v", phs[12], inputs[12])
	}
	// A module outside the repository: no Go2Lean in its Lake directory,
	// and the library is the one that it requires (issue #647).
	lib, err := filepath.Abs(filepath.Join("..", "..", "lean"))
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	toml := "name = \"m\"\n\n[[require]]\nname = \"go2lean\"\npath = \"" + lib + "\"\n"
	if err := os.WriteFile(filepath.Join(mod, "lakefile.toml"), []byte(toml), 0o644); err != nil {
		t.Fatal(err)
	}
	// Test the library directory, a downstream module and the repository
	// root. Only U(1) reaches a formatting fallback and returns on both sides.
	for _, leanDir := range []string{lib, mod, filepath.Join("..", "..")} {
		wantUnknown := []string{"P(3)", "P(5)", `R("a")`, `R("c")`, "U(1)", `F("y")`, "Env(1)"}
		r := &Report{}
		r.compare(leanDir, res, calls, goOut, leanOut, nil, phs, inputs)
		var differ, unknown []string
		for _, m := range r.Mismatches {
			differ = append(differ, m.Call)
		}
		for _, u := range r.Unknown {
			unknown = append(unknown, u.Call)
		}
		// R("b"): the function reads a file, but this call did not. R("e"):
		// the call read a file, but Go panics and the model returns, which
		// no input explains. E("HOME"): the environment has no tick, so no
		// call can show that it read it.
		// R("f"): the function can read a file (the review of #670 found
		// that a static lookup excused it), but this call printed no input.
		// U(0): same matches unknownText with "panic", but a panic is not a
		// result.
		// F("x"): the function can parse a float, but this call printed no
		// placeholder (before the end of #660, parseFloatValue was computed
		// once, when the program started, and a static lookup excused it).
		// Env(1) stays model unknown: environList is a constant, which no
		// call can show that it read (the static lookup is left for them).
		wantDiffer := []string{"A(0)", "B(0)", "P(4)", `F("x")`, `F("1")`, `E("HOME")`, `R("b")`, `R("e")`, "U(0)", "B(5)", `R("f")`}
		if !slices.Equal(differ, wantDiffer) {
			t.Errorf("%s: differences %v, want %v", leanDir, differ, wantDiffer)
		}
		if !slices.Equal(unknown, wantUnknown) {
			t.Errorf("%s: model unknown %v, want %v", leanDir, unknown, wantUnknown)
		}
	}
}

// The fixed placeholders are those whose definition ignores its arguments:
// the compiled model computes them once, so a call cannot show that it
// reached them. The others are known only from what a call printed.
func TestFixedPlaceholders(t *testing.T) {
	lib := computeLibOpaque(filepath.Join("..", "..", "lean"))
	var fixed []string
	for p := range lib.fixed {
		fixed = append(fixed, p)
	}
	slices.Sort(fixed)
	// Only the constants: a stand-in that ignores the arguments of its
	// function uses placeholderOn, which is printed at each call (#660).
	if want := []string{"environList", "flagArgList", "flagParseExit", "osArgs"}; !slices.Equal(fixed, want) {
		t.Errorf("fixed placeholders %v, want %v", fixed, want)
	}
	for _, p := range []string{"parseFloatError", "parseFloatValue", "envText", "nanBits64", "extremeDate", "erfValue", "bytes.Buffer.Grow", "sprintfOther", "sprintOther", "sprintlnOther", "errorfOther", "powValue", "hypotValue", "writerCount", "unstableOrder", "hashDigest", "readerAbort", "fileBytes"} {
		if lib.fixed[p] {
			t.Errorf("%s is fixed", p)
		}
	}
	// libOpaque reads the stand-ins of placeholderOn too: otherwise one
	// whose argument is a constant (placeholderOn "x" ()) would be computed
	// once and missing from the fixed list above, with no test failing.
	seen := map[string]bool{}
	for _, ps := range lib.reach {
		for _, p := range ps {
			seen[p] = true
		}
	}
	for _, p := range []string{"parseFloatValue", "erfValue", "nanBits64", "envText", "bytes.Buffer.Grow", "jsonDecodeError", "extremeJoinPath"} {
		if !seen[p] {
			t.Errorf("libOpaque does not read the placeholderOn stand-in %s", p)
		}
	}
}

// Each input placeholder is a placeholder of the library, printed at each
// call (not fixed).
func TestInputPlaceholdersExist(t *testing.T) {
	lib := computeLibOpaque(filepath.Join("..", "..", "lean"))
	all := map[string]bool{}
	for _, ps := range lib.reach {
		for _, p := range ps {
			all[p] = true
		}
	}
	for p := range inputPlaceholders {
		if !all[p] {
			t.Errorf("%s is not a placeholder of the library", p)
		}
		if lib.fixed[p] {
			t.Errorf("%s is fixed: use placeholderAt with its tick", p)
		}
	}
}
