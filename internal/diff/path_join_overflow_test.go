package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"
)

// TestPathJoinOverflow exercises the int arithmetic from Go 1.24.11
// path/path.go:155–163 without allocating the corresponding buffers.
// For example, 2^30 references to the same 2^33-byte string overflow the
// capacity. Doubling the repeat count wraps the sum to zero before make.
func TestPathJoinOverflow(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var proof strings.Builder
	proof.WriteString(`import Go2Lean.Path
open Go2Lean Go2Lean.Std

example : Path.joinOverflow (2^33 * 2^30) (2^30) = .panic "makeslice: cap out of range" := by rfl
example : Path.joinAction ((2^62 + 1) * 4) 4 = .overflow := by decide
example : Path.joinOverflow ((2^62 + 1) * 4) 4 = .panic "growslice: len out of range" := by rfl

example (es : Slice GoString) (h : Strings.sizes es.data.toList = 2^64) :
    pathJoin es = .ok (GoString.ofBytes []) := by
  rw [pathJoin_eq, h]
  rfl

-- Unix filepath.Join uses strings.Join, which checks before overflowing.
example (es : Slice GoString)
    (h : Strings.sizes (es.data.toList.dropWhile (fun e => e.data.size == 0)) = 2^64)
    (hn : 2 ≤ (es.data.toList.dropWhile (fun e => e.data.size == 0)).length) :
    filepathJoin es = .error (.panic "strings: Join output length overflow") := by
  have hp : Path.filepathJoinPanics es.data.toList = true := by
    simp only [Path.filepathJoinPanics, Strings.joinPanics, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, h]
    exact ⟨hn, Or.inr (by omega)⟩
  rw [filepathJoin_eq, hp]
  rfl

`)
	for _, tc := range []struct{ size, count int64 }{
		{0, 0}, {0, 3}, {1<<62 - 1, 2}, {1 << 62, 2}, {1 << 33, 1 << 30}, {1 << 33, 1 << 31},
	} {
		total := tc.size * tc.count
		action := "build"
		switch {
		case total == 0:
			action = "empty"
		case total+tc.count-1 < 0:
			action = "overflow"
		}
		fmt.Fprintf(&proof, "example : Path.joinAction (%d * %d) %d = .%s := by decide\n", tc.size, tc.count, tc.count, action)
	}
	if out, err := runLeanFile(lean, proof.String(), false); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
