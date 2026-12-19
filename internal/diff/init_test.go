package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// Init functions that fill tables (issue #69): a map that init fills from a
// slice (the kindOrder of Argo CD), a slice with no initial value, a sum,
// an array, a struct, and two init functions that run in the order of the
// source, the second one reading what the first one wrote. The functions
// read the tables; Go and the model must agree on each value.
const initSrc = `package initdiff

import "strings"

var kinds = []string{"Namespace", "NetworkPolicy", "Service", "Deployment", "Job"}

var kindOrder = map[string]int{}

var squares []int

var total int

var limit = 6

var byLen [8]int

type stats struct {
	N    int
	Last string
}

var st stats

var upper map[string]string

var prefixes = []string{"a", "b"}

func init() {
	for i, k := range kinds {
		kindOrder[k] = i - len(kinds)
	}
}

func init() {
	squares = make([]int, 0, limit)
	for i := range limit {
		squares = append(squares, i*i-3)
	}
	for _, s := range squares {
		total += s
	}
	if total > 1000 {
		return
	}
	kindOrder["Pod"] = total
	delete(kindOrder, "Job")
}

func init() {
	for k, v := range kindOrder {
		if v < 0 {
			byLen[len(k)%8] += v
		}
		st.N++
	}
	st.Last = kinds[len(kinds)-1]
	upper = make(map[string]string)
	for _, k := range kinds {
		upper[k] = strings.ToUpper(k)
	}
	prefixes = append(prefixes, "c")
}

func kindAt(i uint8) string {
	all := []string{"Namespace", "NetworkPolicy", "Service", "Deployment", "Job", "Pod", "Secret"}
	return all[int(i)%len(all)]
}

func Order(i uint8) int { return kindOrder[kindAt(i)] }

func HasOrder(i uint8) bool {
	_, ok := kindOrder[kindAt(i)]
	return ok
}

func Less(i, j uint8) bool { return kindOrder[kindAt(i)] < kindOrder[kindAt(j)] }

func Count() int { return len(kindOrder) }

func Square(i int8) int { return squares[i] }

func Squares() int { return len(squares) }

func Total() int { return total }

func ByLen(i uint8) int { return byLen[i%8] }

func Stats() int { return st.N*100 + len(st.Last) }

func Upper(i uint8) string { return upper[kindAt(i)] }

func Prefix(i uint8) string { return prefixes[int(i)%len(prefixes)] }
`

// TestInitTables is the differential test of init functions that fill
// package-level variables (issue #69).
func TestInitTables(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	files := map[string]string{
		"go.mod":  "module initdiff\n\ngo 1.24\n",
		"init.go": initSrc,
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"Order", "HasOrder", "Less", "Count", "Square", "Squares", "Total", "ByLen", "Stats", "Upper", "Prefix"} {
		if slices.Contains(rep.Skipped, fn) {
			t.Errorf("%s is skipped", fn)
		}
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls", rep.Calls)
}
