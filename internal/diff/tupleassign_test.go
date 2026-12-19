package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// In a multiple assignment Go evaluates the index and map key operands of
// the targets, and the right-hand sides, before any assignment (issue #335).
// The model assigned i first and then indexed with the new i. A map swap
// made Lean that did not build (issue #343).
const tupleAssignSrc = `package p

func IndexAfter() int {
	a := []int{0, 0, 0}
	i := 0
	i, a[i] = 1, 2
	return i*1000 + a[0]*100 + a[1]*10 + a[2]
}

func IndexBefore() int {
	a := []int{0, 0, 0}
	i := 0
	a[i], i = 2, 1
	return i*1000 + a[0]*100 + a[1]*10 + a[2]
}

func MapKey() int {
	m := map[int]int{0: 0, 1: 0}
	i := 0
	i, m[i] = 1, 7
	return i*100 + m[0]*10 + m[1]
}

func MapKeyFromTarget() int {
	m := map[int]int{0: 1, 1: 2}
	m[0], m[m[0]] = 7, m[0]+m[1]
	return m[0]*100 + m[1]
}

func Pair(s []int) (int, int) {
	s[0] = 9
	return 1, 2
}

func FromCall() int {
	s := []int{0, 0}
	i := 0
	i, s[i] = Pair(s)
	return i*100 + s[0]*10 + s[1]
}

func MapSwap() int {
	m := map[int]int{0: 1, 1: 2}
	m[0], m[1] = m[1], m[0]
	return m[0]*10 + m[1]
}
`

func TestTupleAssignOrder(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	dir := t.TempDir()
	for name, src := range map[string]string{"go.mod": "module tupledemo\n\ngo 1.24\n", "p/p.go": tupleAssignSrc} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	rep, err := Run(filepath.Join(dir, "p"), Options{LeanDir: lean, Cases: 5, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"IndexAfter", "IndexBefore", "MapKey", "MapKeyFromTarget", "FromCall", "MapSwap"} {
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
}
