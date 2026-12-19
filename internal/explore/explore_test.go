package explore

import (
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func lean(t *testing.T) string {
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	return filepath.Join("..", "..", "lean")
}

// TestFindsDeadlock is the first half of the exit test of issue #7: the
// bounded check finds the seeded deadlock, with the Go positions.
func TestFindsDeadlock(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "pooldeadlock"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "DEADLOCK") {
		t.Fatalf("no deadlock found: %+v", res)
	}
	// The blocked goroutines are at wg.Wait and at the send of a result.
	for _, want := range []string{"pooldeadlock.go:32", "pooldeadlock.go:41"} {
		if !strings.Contains(res[0].Output, want) {
			t.Errorf("the trace has no %s:\n%s", want, res[0].Output)
		}
	}
	t.Log(res[0].Output)
}

// A send on a nil channel waits forever. The model took the nil channel for
// the first channel of the program, and found no deadlock (issue #185).
func TestNilChannel(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "nilchan"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "DEADLOCK") ||
		!strings.Contains(res[0].Output, "nilchan.go:11") {
		t.Fatalf("no deadlock at the send on the nil channel: %+v", res)
	}
}

// TestInvariants is the exit test of step 1 of docs/design/tla.md: the
// //lean:always conditions of examples/pipeline hold in each state
// (examples.pipeline.Run.always_1 and always_2 prove it), and the search
// finds the state where the condition of pipelinebad is false.
func TestInvariants(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "pipeline"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK || !strings.Contains(res[0].Output, "each invariant holds") {
		t.Fatalf("pipeline: %+v", res)
	}
	res, err = Run(filepath.Join("testdata", "pipelinebad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK {
		t.Fatalf("pipelinebad: the false condition was not found: %+v", res)
	}
	// The condition is false after the third send, and the trace has the
	// positions of the goroutines there.
	for _, want := range []string{"INVARIANT len(in) + len(out) <= 2 is false", "after 6 steps", "pipelinebad.go:16", "pipelinebad.go:22"} {
		if !strings.Contains(res[0].Output, want) {
			t.Errorf("the output has no %q:\n%s", want, res[0].Output)
		}
	}
}

// A panic call is an assertion: the search finds the schedule where it runs.
func TestPanicCall(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "unordered"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "PANIC") ||
		!strings.Contains(res[0].Output, "unordered.go:15") {
		t.Fatalf("the panic was not found: %+v", res)
	}
}

// TestSelectAndCalls is the exit test of step 2 of docs/design/tla.md: the
// worker pool of examples/cancel has no deadlock and no lost job for each
// point where the environment stops it (examples.cancel.Run.safe proves
// it), and the search finds the job that the worker of cancelbad drops.
func TestSelectAndCalls(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "cancel"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK {
		t.Fatalf("cancel: %+v", res)
	}
	res, err = Run(filepath.Join("testdata", "cancelbad"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	// The trace goes through the function that Run calls, and ends at the
	// panic of the check.
	if len(res) != 1 || res[0].OK || !strings.Contains(res[0].Output, "PANIC") ||
		!strings.Contains(res[0].Output, "goroutine 0 (submit)") || !strings.Contains(res[0].Output, "cancelbad.go:41") {
		t.Fatalf("cancelbad: the lost job was not found: %+v", res)
	}
}

// TestSelectRules checks the rules of select in the model against what Go
// does: each system of testdata/selects says what it must give.
func TestSelectRules(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "selects"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"Ready":              "no deadlock and no panic",
		"DefaultWithPartner": "PANIC",
		"CaseWithPartner":    "PANIC",
		"Both":               "PANIC",
		"Blocked":            "DEADLOCK",
		"SendClosed":         "PANIC",
		"Loop":               "no deadlock and no panic",
		"Forever":            "DEADLOCK",
	}
	if len(res) != len(want) {
		t.Fatalf("%d systems, want %d", len(res), len(want))
	}
	for _, r := range res {
		if !strings.Contains(r.Output, want[r.System]) {
			t.Errorf("%s: want %s:\n%s", r.System, want[r.System], r.Output)
		}
	}
}

// Calls of functions give the results that Go gives: testdata/calls panics
// if one does not. A //lean:always condition reads the variables of the
// //lean:system function while it is in a call.
func TestCalls(t *testing.T) {
	res, err := Run(filepath.Join("testdata", "calls"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK || !strings.Contains(res[0].Output, "each invariant holds") {
		t.Fatalf("calls: %+v", res)
	}
}

// The corrected pool has no deadlock; examples.pool.Pool.safe proves it.
func TestCorrectPool(t *testing.T) {
	res, err := Run(filepath.Join("..", "..", "examples", "pool"), lean(t))
	if err != nil {
		t.Fatal(err)
	}
	if len(res) != 1 || !res[0].OK {
		t.Fatalf("pool: %+v", res)
	}
}
