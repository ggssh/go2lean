package main

import (
	"bufio"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

var (
	leanErrorRE = regexp.MustCompile(`^error: (\S+\.lean):(\d+):(\d+): (.*)$`)
	theoremRE   = regexp.MustCompile(`^theorem (\S+)\.correct(?:_below)?\b`)
	defRE       = regexp.MustCompile("^(?:def|abbrev) (\\S+)")
	docPosRE    = regexp.MustCompile("^/-- `func .*` \\((\\S+):(\\d+)\\)(?:, a function literal in \\S+)? -/")
)

// goPositions maps the Lean errors in the output of lake build to the Go
// functions that they are about. A failed proof in <pkg>_proofs.lean is
// about the contract of the function whose theorem has the error; an error
// in <pkg>_gen.lean is about the function whose definition has it. The Go
// position comes from the doc comment that the translator writes before
// each def, with the directory of the file.
func goPositions(leanDir, output string) []string {
	var out []string
	seen := map[string]bool{}
	for _, line := range strings.Split(output, "\n") {
		m := leanErrorRE.FindStringSubmatch(strings.TrimSpace(line))
		if m == nil {
			continue
		}
		file, msg := m[1], m[4]
		n, _ := strconv.Atoi(m[2])
		path := filepath.Join(leanDir, file)
		var fn, what string
		switch {
		case strings.HasSuffix(file, "_proofs.lean"):
			fn = enclosing(path, n, theoremRE)
			what = "the proof of its contract failed"
			path = strings.TrimSuffix(path, "_proofs.lean") + "_gen.lean"
		case strings.HasSuffix(file, "_gen.lean"):
			fn = enclosing(path, n, defRE)
			fn = strings.TrimSuffix(fn, ".spec")
			what = "the generated model does not compile (a translator defect: please report it)"
		default:
			continue
		}
		if fn == "" {
			continue
		}
		pos := docPosition(path, fn)
		if d := filepath.Dir(file); pos != "?" && d != "." {
			pos = filepath.ToSlash(filepath.Join(d, pos))
		}
		key := pos + fn + what
		if seen[key] {
			continue
		}
		seen[key] = true
		out = append(out, fmt.Sprintf("%s: %s: %s\n    %s:%d: %s", pos, fn, what, file, n, msg))
	}
	return out
}

// enclosing gives the name that re finds on the last line at or before line n.
func enclosing(path string, n int, re *regexp.Regexp) string {
	f, err := os.Open(path)
	if err != nil {
		return ""
	}
	defer f.Close()
	name := ""
	sc := bufio.NewScanner(f)
	for i := 1; sc.Scan() && i <= n; i++ {
		if m := re.FindStringSubmatch(sc.Text()); m != nil {
			name = m[1]
		}
	}
	return name
}

// docPosition gives the Go position in the doc comment before "def fn".
func docPosition(genPath, fn string) string {
	b, err := os.ReadFile(genPath)
	if err != nil {
		return "?"
	}
	lines := strings.Split(string(b), "\n")
	for i, l := range lines {
		if strings.HasPrefix(l, "def "+fn+" ") && i > 0 {
			if m := docPosRE.FindStringSubmatch(lines[i-1]); m != nil {
				return m[1] + ":" + m[2]
			}
		}
	}
	return "?"
}
