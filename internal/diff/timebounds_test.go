package diff

import (
	"fmt"
	"math"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// TestTimeBounds compares both seconds and the normalized fraction at the
// former clamp (#465) and at the limits of Go's seconds since year one.
func TestTimeBounds(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Time
open Go2Lean

def parts (r : GoM Time) : GoM (Int64 × Int64) := do
  let t ← r
  return (← Std.timeUnix t, ← Std.timeNanosecond t)

example : Std.timeDateNew 200000000000 1 1 0 0 0 0 Location.utc =
    .ok (extremeDate 200000000000 1 1 0 0 0 0) := by rfl

example : Std.timeAddDate {ns := 0} 200000000000 0 0 =
    .ok (extremeDate 200000001970 1 1 0 0 0 0) := by rfl

example : Std.timeAddDate {ns := timeLimit} 1 0 0 =
    .ok (Std.extremeAddDate {ns := timeLimit} 1 0 0) := by rfl
`)
	const unixToInternal int64 = 62135596800
	for _, tc := range []struct {
		internal, nsec int64
		d              time.Duration
	}{
		{1<<62 - 1 + unixToInternal, 0, 2 * time.Second},
		{-1<<62 + 1 + unixToInternal, 0, -2 * time.Second},
		{1<<62 - 1 + unixToInternal, 900000000, 3 * time.Second},
		{-1<<62 + 1 + unixToInternal, 100000000, 3 * time.Second},
		{math.MaxInt64, 999999999, 1},
		{math.MaxInt64, 123, 2 * time.Second},
		{math.MinInt64, 0, -1},
		{math.MinInt64 + 1, 0, -time.Second},
		{math.MinInt64 + 1, 123, -2 * time.Second},
	} {
		base := time.Unix(tc.internal-unixToInternal, tc.nsec).UTC()
		for _, call := range []struct {
			name   string
			result time.Time
		}{
			{"timeAdd", base.Add(tc.d)}, {"timeRound", base.Round(tc.d)}, {"timeTruncate", base.Truncate(tc.d)},
		} {
			fmt.Fprintf(&src, "example : parts (Std.%s { ns := zeroTimeNs + (%d) * 1000000000 + %d } (%d)) = .ok ((%d), %d) := by rfl\n", call.name, tc.internal, tc.nsec, tc.d, call.result.Unix(), call.result.Nanosecond())
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("time bounds: %v\n%s", err, out)
	}
}
