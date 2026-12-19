package diff

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

// Package-level variables that change (issue #134): counters, caches in
// package maps (the Argo CD pattern: a package map that a function fills and
// others read), variables that init fills and functions change, a slice that
// grows, a struct, an error, the top of a stack of //lean:heap nodes, and
// panics after a write. The calls of the functions mix, and Go runs them one
// after the other in one process, so a call reads what the calls before it
// wrote; the model runs them from one state.
const pkgStateSrc = `package statediff

import (
	"errors"
	"strings"
)

var calls int

var hits, misses = 0, 0

var cache = map[string]int{}

var kindOrder = map[string]int{}

var kinds = []string{"Namespace", "Service", "Deployment"}

func init() {
	for i, k := range kinds {
		kindOrder[k] = i
	}
	calls = len(kindOrder)
}

var log []string

type stats struct {
	N    int
	Last string
	seen map[string]bool
}

var st = stats{seen: map[string]bool{}}

var lastErr error

var grid [4]int

//lean:heap
type node struct {
	val  int
	next *node
}

var top *node

var depth int

func keyOf(i uint8) string {
	all := []string{"a", "b", "c", "Namespace", "Pod", "Service", ""}
	return all[int(i)%len(all)]
}

func Next() int {
	calls++
	return calls
}

func Calls() int { return calls }

// Lookup is a cache in a package map: a miss fills it.
func Lookup(i uint8) int {
	k := keyOf(i)
	if v, ok := cache[k]; ok {
		hits++
		return v
	}
	misses++
	v := len(k)*10 + int(i)%3
	cache[k] = v
	return v
}

func Stats() (int, int, int) { return hits, misses, len(cache) }

func Forget(i uint8) {
	delete(cache, keyOf(i))
}

func Reset() {
	cache = map[string]int{}
	hits, misses = 0, 0
}

// SetOrder changes a table that init filled.
func SetOrder(i uint8, v int8) {
	kindOrder[keyOf(i)] = int(v)
}

func Order(i uint8) int { return kindOrder[keyOf(i)] }

func Less(i, j uint8) bool { return kindOrder[keyOf(i)] < kindOrder[keyOf(j)] }

func Log(i uint8) int {
	log = append(log, keyOf(i))
	st.N++
	st.Last = keyOf(i)
	st.seen[st.Last] = true
	grid[int(i)%4] += int(i)
	return len(log)
}

func LogAll(n uint8) {
	log = append(log, kinds...)
	if n%5 == 0 {
		log = nil
	}
}

func Joined() string { return strings.Join(log, ",") }

func Seen(i uint8) bool { return st.seen[keyOf(i)] }

func StatsN() (int, string, int) { return st.N, st.Last, grid[1] + grid[3] }

func Sum() int {
	s := 0
	for _, v := range cache {
		s += v
	}
	for _, k := range log {
		s += len(k)
	}
	return s
}

// Fail writes, then panics for some inputs: the write is lost with the
// program.
func Fail(i uint8) string {
	calls += 100
	if i%4 == 0 {
		panic("fail")
	}
	lastErr = errors.New(keyOf(i))
	return lastErr.Error()
}

func LastErr() bool { return lastErr != nil }

func Push(v int8) int {
	top = &node{val: int(v), next: top}
	depth++
	return depth
}

func Pop() int {
	if top == nil {
		return -1
	}
	v := top.val
	top = top.next
	depth--
	return v
}

func Peek() int {
	if top == nil {
		return -1
	}
	return top.val
}

// Countdown loops on a variable.
func Countdown(n uint8) int {
	depth = int(n % 10)
	steps := 0
	//lean:decreases depth
	for depth > 0 {
		depth--
		steps++
	}
	return steps
}
`

func pkgStateDir(t *testing.T) string {
	dir := t.TempDir()
	files := map[string]string{
		"go.mod":   "module statediff\n\ngo 1.24\n",
		"state.go": pkgStateSrc,
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// TestPkgState is the differential test of package-level variables that
// change (issue #134).
func TestPkgState(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(pkgStateDir(t), Options{LeanDir: lean, Cases: 25, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range []string{"Next", "Lookup", "Stats", "Forget", "Reset", "SetOrder", "Order", "Less", "Log", "LogAll", "Joined", "Seen", "StatsN", "Sum", "Fail", "LastErr", "Push", "Pop", "Peek", "Countdown"} {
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

// TestPkgStateDefect checks that the differential test finds a write of a
// package-level variable that the model loses.
func TestPkgStateDefect(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(pkgStateDir(t), Options{LeanDir: lean, Cases: 10, Seed: 2, Defect: "state-drop-write"})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Mismatches) == 0 {
		t.Fatal("the differential test did not find the lost writes")
	}
	t.Logf("%d differences", len(rep.Mismatches))
}
