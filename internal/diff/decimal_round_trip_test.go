package diff

import (
	"fmt"
	"math"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestDecimalRoundTrip compares both the emitted bytes and the parsed
// uint64 near each decimal width change. The integers around 2^53 must
// stay distinct here, even though a conversion to float64 can round.
func TestDecimalRoundTrip(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.DecimalRoundTrip
open Go2Lean

def agrees (u : UInt64) (want : GoString) (parsed : UInt64) : Bool :=
  match Std.strconvFormatUint u 10 with
  | .ok s =>
    match Std.strconvParseUint s 10 64 with
    | .ok (v, none) => s == want && v == parsed
    | _ => false
  | _ => false

`)
	inputs := []uint64{1<<53 - 1, 1 << 53, 1<<53 + 1, 1<<63 - 1, 1 << 63, math.MaxUint64}
	for p := uint64(1); ; p *= 10 {
		inputs = append(inputs, p-1, p)
		if p > math.MaxUint64/10 {
			break
		}
	}
	for _, u := range inputs {
		s := strconv.FormatUint(u, 10)
		v, err := strconv.ParseUint(s, 10, 64)
		if err != nil || v != u {
			t.Fatalf("Go round trip of %d through %q gave %d, %v", u, s, v, err)
		}
		fmt.Fprintf(&src, "#guard agrees %d %s %d\n", u, stringValue(s).leanLit, v)
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("decimal round trip: %v\n%s", err, out)
	}
}
