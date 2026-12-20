package translate

import (
	"os"
	"os/exec"
	"regexp"
	"sort"
	"strings"
)

// The Go toolchain that the models of go2lean assume (issues #469, #470).
//
// This is the one authoritative place. The Lean tables of `unicode` (the
// copy in std/unicode, `tablesVersion`) are made from the standard library of
// TargetGo, which has Unicode TargetUnicode. A proof about a function that
// reads those tables (casing, folding, IsPrint, quoting, the `unicode`
// predicates) is a proof about TargetUnicode. Another Go can give another
// result for the runes that changed between Unicode versions (Go 1.24 has
// Unicode 15.0.0: 10,615 runes differ for IsPrint, 55 for ToLower).
// TestTargetMatchesTables keeps this and std/unicode/tables.go the same.
const (
	TargetGo      = "1.27.4"
	TargetUnicode = "17.0.0"
)

// unicodeUseRE matches the names, in generated Lean, of the models whose
// result depends on the Unicode tables. When a model starts to read the
// tables, add its name here: `check`, `gen` and `run-diff` use this list to
// say that the result is about TargetUnicode.
var unicodeUseRE = regexp.MustCompile(
	`\bGo2Lean\.Unicode\.\w+` + // a call of the unicode package
		`|\bStd\.(?:strings|bytes)(?:ToLower|ToUpper|ToTitle|Title|EqualFold)\b` +
		`|\bStd\.strconv\w*(?:Quote|IsPrint|IsGraphic)\w*` +
		`|\bStd\.regexp(?:Replace|Expand)\w*` + // names in templates are Unicode letters
		// The parser: a pattern with \p{C} or a category name is accepted and
		// matched by the tables of the Go that runs it, for a constant or a
		// nonconstant pattern (#561).
		`|\bStd\.regexp(?:Compile|MustCompile|MatchStringPat)\b` +
		// The error texts quote the input with strconv.Quote, which asks
		// IsPrint (#481 of Codex: strconv, fmt.Errorf %q, net/url errors).
		`|\bStd\.strconv(?:ParseInt|ParseUint|ParseFloat|ParseBool|Atoi|Unquote\w*)\b` +
		`|\bStd\.fmt\w*(?:Errorf|Sprintf)\w*` +
		`|\bStd\.url(?:Parse|PathUnescape|QueryUnescape)\b`)

// UnicodeUses gives the models in the generated Lean text gen whose results
// depend on the Unicode version, sorted and without duplicates.
func UnicodeUses(gen string) []string {
	seen := map[string]bool{}
	var out []string
	for _, m := range unicodeUseRE.FindAllString(gen, -1) {
		m = strings.TrimPrefix(m, "Go2Lean.")
		if !seen[m] {
			seen[m] = true
			out = append(out, m)
		}
	}
	sort.Strings(out)
	return out
}

// AssumptionNote is the sentence for a package that uses the models in uses.
func AssumptionNote(uses []string) string {
	if len(uses) == 0 {
		return ""
	}
	return "assumes the Unicode " + TargetUnicode + " tables of Go " + TargetGo +
		" (" + strings.Join(uses, ", ") + "): another Go can give other results for the runes that changed between Unicode versions"
}

// Toolchain is the Go that runs the real code.
type Toolchain struct {
	Go      string // "go1.24.7"
	Unicode string // "15.0.0"
}

var unicodeVersionRE = regexp.MustCompile(`(?m)^const Version = "([^"]+)"`)

// FindToolchain asks the `go` command on the path, run in dir, for its
// version and the Unicode version of its standard library (read from
// GOROOT/src/unicode/tables.go). It gives an empty Unicode if it cannot
// tell; callers must treat that as unknown, not as the target.
func FindToolchain(dir string) Toolchain {
	var tc Toolchain
	run := func(arg string) string {
		cmd := exec.Command("go", "env", arg)
		cmd.Dir = dir
		out, err := cmd.Output()
		if err != nil {
			return ""
		}
		return strings.TrimSpace(string(out))
	}
	tc.Go = run("GOVERSION")
	if root := run("GOROOT"); root != "" {
		if src, err := os.ReadFile(root + "/src/unicode/tables.go"); err == nil {
			if m := unicodeVersionRE.FindSubmatch(src); m != nil {
				tc.Unicode = string(m[1])
			}
		}
	}
	return tc
}

// Matches says whether the Unicode version is the one of the models.
func (t Toolchain) Matches() bool { return t.Unicode == TargetUnicode }

// Describe is the toolchain for a message.
func (t Toolchain) Describe() string {
	u := t.Unicode
	if u == "" {
		u = "an unknown Unicode version"
	} else {
		u = "Unicode " + u
	}
	g := t.Go
	if g == "" {
		g = "an unknown Go"
	}
	return g + ", " + u
}
