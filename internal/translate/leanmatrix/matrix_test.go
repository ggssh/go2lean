// Package leanmatrix has the test of the names that are Lean tokens (issue
// #364). It is its own package so that its time of a few minutes is not a part
// of the time of the test of another package.
package leanmatrix

import (
	"fmt"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// nameCandidates are the Go names that the matrix test uses: every token of
// the Lean parser that reads like an identifier (translate.LeanTokenWords),
// and the names that are not tokens but that a Lean file uses for something
// else (result, Nat, GoM, ...). A Go keyword cannot be a Go name.
func nameCandidates(tokens bool) []string {
	extra := []string{
		// Names that are not tokens, but that Lean or the translator use for
		// something else (a function, a variable of the generated code).
		"id", "rec", "recOn", "casesOn", "noConfusion", "below", "brecOn", "rfl", "x", "xs", "n", "h", "_h", "s", "ok", "this", "sorry_", "fun_", "match_",
		"end_", "in_", "default_", "h0", "r", "arg0", "arg1", "_t", "t_1", "x_1",
		// Names with a letter that Go has and Lean has not, or that Lean has.
		"π", "héllo", "日本", "Ωx", "αβ", "λ", "λx", "xλ", "Σ", "Π", "Πi", "ℕ", "Ünï",
	}
	// The names that the generated code writes without a namespace (issues
	// #390, #549): a Go name of them must not hide them. And the binder names
	// of the translator.
	extra = append(extra, translate.LeanReservedNames...)
	extra = append(extra, translate.LeanNamespaceNames...)
	extra = append(extra, "s0", "s1", "mem", "old_h", "v_1", "h0_1")
	seen := map[string]bool{}
	var out []string
	words := extra
	if tokens {
		words = slices.Clone(translate.LeanTokenWords)
	}
	for _, w := range words {
		// true and false: the contracts of go2lean are Go code that names
		// them, so a package that redeclares them does not type check.
		if seen[w] || token.IsKeyword(w) || w == "true" || w == "false" || w == "init" || w == "main" || w == "_" {
			continue
		}
		seen[w] = true
		out = append(out, w)
	}
	sort.Strings(out)
	return out
}

// positionSources gives, for each position where a Go name can be, the Go
// package that uses each of the names there. The names that would be the
// same Lean name in a package (a function and a type of one name) cannot
// be in one Go package, so each position is a package.
func positionSources(words []string) map[string]string {
	pkgs := map[string]*strings.Builder{}
	add := func(pos, format string, args ...any) {
		b := pkgs[pos]
		if b == nil {
			b = &strings.Builder{}
			b.WriteString("package p\n\n")
			pkgs[pos] = b
		}
		fmt.Fprintf(b, format, args...)
		b.WriteString("\n")
	}
	// The other names of the sources are zq, zs, ... so that none of them
	// is one of the names that are tried.
	for i, w := range words {
		// A name that a contract cannot use: a form of the contract language.
		contract := func(s string) string {
			if contractWords[w] {
				return ""
			}
			return s
		}
		// Inside a function: a parameter (used in a contract), a local, a
		// range variable, a loop variable, a named result, a closure
		// parameter and result, a tuple, a switch and a type switch.
		add("func", contract("//lean:requires %[2]s >= 0\n")+"//lean:ensures result >= 0\nfunc Param%[1]d(%[2]s int) int {\n\tif %[2]s < 0 {\n\t\treturn 0\n\t}\n\treturn %[2]s\n}", i, w)
		add("func", "func Local%[1]d(zs string) int {\n\t%[2]s := []string{zs}\n\treturn len(%[2]s)\n}", i, w)
		add("func", "func Mut%[1]d(zx uint8) int {\n\tvar %[2]s int = int(zx)\n\t%[2]s++\n\treturn %[2]s\n}", i, w)
		add("func", "func Range%[1]d(zxs []int) int {\n\tzn := 0\n\tfor _, %[2]s := range zxs {\n\t\tif %[2]s > 0 {\n\t\t\tzn++\n\t\t}\n\t}\n\treturn zn\n}", i, w)
		add("func", "func Loop%[1]d() int {\n\tzn := 0\n\t//lean:decreases 3 - zn\n\tfor %[2]s := 0; %[2]s < 3; %[2]s++ {\n\t\tzn += %[2]s\n\t}\n\treturn zn\n}", i, w)
		add("func", "func Named%[1]d(zx int) (%[2]s int) {\n\t%[2]s = zx\n\treturn\n}", i, w)
		add("func", "func Closure%[1]d(zx int) int {\n\tzf := func(%[2]s int) int { return %[2]s + 1 }\n\treturn zf(zx)\n}", i, w)
		add("func", "func Tuple%[1]d(zm map[int]int, zx int) int {\n\t%[2]s, zok := zm[zx]\n\tif zok {\n\t\treturn %[2]s\n\t}\n\treturn 0\n}", i, w)
		add("func", "func TypeSwitch%[1]d(zx any) int {\n\tswitch %[2]s := zx.(type) {\n\tcase int:\n\t\treturn %[2]s\n\t}\n\treturn 0\n}", i, w)
		// A function, and a call of it.
		add("funcname", "func %[1]s(zx int) int { return zx }\n\nfunc Call%[2]d(zx int) int { return %[1]s(zx) + %[1]s(1) }", w, i)
		// A struct type with a field of the name, a literal, a read, a
		// write, and a contract that reads it. The type has the name too.
		add("struct", contract("//lean:ensures result.%[1]s >= 0 && zv.%[1]s >= 0\n")+"func Lit%[2]d(zv %[1]s, zx int) %[1]s {\n\tif zx > 0 {\n\t\treturn %[1]s{%[1]s: zx}\n\t}\n\treturn %[1]s{}\n}\n\ntype %[1]s struct {\n\t%[1]s int\n}\n\nfunc Field%[2]d(zv %[1]s) int {\n\tzv.%[1]s++\n\treturn zv.%[1]s\n}\n\nfunc Ptr%[2]d(zv *%[1]s) { zv.%[1]s = 2 }", w, i)
		add("field", "type S%[1]d struct {\n\t%[2]s int\n\tzb int\n}\n\n"+contract("//lean:ensures result.%[2]s >= 0 && zv.%[2]s >= 0\n")+"func Field%[1]d(zv S%[1]d) S%[1]d {\n\tzv.%[2]s = zv.%[2]s + zv.zb\n\treturn S%[1]d{%[2]s: zv.%[2]s, zb: 1}\n}\n\nfunc Ptr%[1]d(zv *S%[1]d) int {\n\tzv.%[2]s = 2\n\treturn zv.%[2]s\n}", i, w)
		// A method of the name, a parameter of the name in a method, and an
		// interface method.
		add("method", "type T%[1]d struct{ za int }\n\nfunc (zt T%[1]d) %[2]s() int { return zt.za }\n\nfunc (zt *T%[1]d) Set%[1]d(%[2]s int) { zt.za = %[2]s }", i, w)
		add("iface", "type I%[1]d interface{ %[2]s() int }\n\ntype B%[1]d struct{}\n\nfunc (B%[1]d) %[2]s() int { return 1 }\n\nfunc Use%[1]d(zv I%[1]d) int { return zv.%[2]s() }", i, w)
		// A package variable, a constant, and a type.
		add("var", "var %[1]s = 3\n\nfunc Use%[2]d() int { return %[1]s }", w, i)
		add(fmt.Sprintf("varmut%d", i/20), "var %[1]sMut int\n\nfunc Set%[2]d(zx int) { %[1]sMut = zx }", w, i)
		add("const", "const %[1]s = 3\n\nfunc Use%[2]d() int { return %[1]s + 1 }", w, i)
		add("type", "type %[1]s int\n\nfunc Use%[2]d(zx %[1]s) %[1]s { return zx + 1 }", w, i)
		add("generic", "func Gen%[1]d[%[2]s any](zx %[2]s) %[2]s { return zx }", i, w)
	}
	out := map[string]string{}
	for k, b := range pkgs {
		out[k] = b.String()
	}
	return out
}

// contractWords are the names that a contract cannot use for a Go name: its
// quantifiers and its functions (see spec.go).
var contractWords = map[string]bool{
	"exists": true, "forall": true, "old": true, "perm": true, "length": true,
	"has": true, "iterations": true, "entry": true, "decimal": true,
	"returns": true, "result": true,
}

var leanErrRE = regexp.MustCompile(`(?m)^[^\n]*\.lean:\d+:\d+: error: [^\n]*`)

// TestLeanNameMatrix is the matrix of issue #364: a Go name that is a token
// of the Lean parser (matches, using, extends, ...), or another name that Lean
// uses, in each position where go2lean writes a name (a parameter, a local, a
// range variable, a field, a function, a method, a type, a package variable,
// ...), and in a contract. The model of each package must build in Lean.
func TestLeanNameMatrix(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../../..")
	if err != nil {
		t.Fatal(err)
	}
	tmp := t.TempDir()
	for _, tokens := range []bool{true, false} {
		kind := "extra"
		if tokens {
			kind = "token"
		}
		srcs := positionSources(nameCandidates(tokens))
		var positions []string
		for p := range srcs {
			positions = append(positions, p)
		}
		sort.Strings(positions)
		for _, pos := range positions {
			t.Run(kind+"/"+pos, func(t *testing.T) {
				t.Parallel()
				res, err := translate.Sources(map[string][]byte{"p.go": []byte(srcs[pos])}, translate.Options{})
				if err != nil {
					t.Fatalf("translate: %v", err)
				}
				file := filepath.Join(tmp, kind+"_"+pos+"_gen.lean")
				if err := os.WriteFile(file, []byte(res.Gen), 0o644); err != nil {
					t.Fatal(err)
				}
				cmd := exec.Command("lake", "env", "lean", file)
				cmd.Dir = repo
				out, _ := cmd.CombinedOutput()
				errs := leanErrRE.FindAllString(string(out), -1)
				if len(errs) > 0 {
					lines := strings.Split(res.Gen, "\n")
					for i, e := range errs {
						if i == 10 {
							t.Errorf("... and %d more errors", len(errs)-10)
							break
						}
						ctx := ""
						var ln int
						if m := regexp.MustCompile(`\.lean:(\d+):`).FindStringSubmatch(e); m != nil {
							fmt.Sscan(m[1], &ln)
							if ln >= 1 && ln <= len(lines) {
								ctx = "\n    " + strings.TrimSpace(lines[ln-1])
							}
						}
						t.Errorf("%s%s", e, ctx)
					}
				}
			})
		}
	}
}
