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
