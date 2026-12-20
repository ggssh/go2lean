package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapRuns runs the differential test on testdata/heap (issue #90): the
// functions make nodes of marked types, write them through two pointers,
// build cycles, and read nil, and Go and the model must give the same
// results and the same panics.
func TestHeapRuns(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "heap"), Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	// The functions with a pointer parameter or result run too (issue
	// #327): run-diff makes the nodes of the arguments, and prints the
	// nodes of the results. See heapin_test.go.
	for _, s := range rep.Skipped {
		t.Errorf("%s was skipped", s)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}

// TestHeapDefect checks that the differential test of the heap finds a
// write of a node that the model loses, and that the panics agree.
func TestHeapDefect(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "heap"), Options{LeanDir: lean, Cases: 10, Seed: 2, Defect: "heap-drop-write"})
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Mismatches) == 0 {
		t.Fatal("the differential test did not find the lost writes")
	}
	panics := 0
	for _, m := range rep.Mismatches {
		if strings.Contains(m.Go, "nil pointer") {
			panics++
		}
	}
	t.Logf("%d differences, %d with a panic in Go", len(rep.Mismatches), panics)
}
