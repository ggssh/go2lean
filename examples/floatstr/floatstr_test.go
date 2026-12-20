package floatstr

import (
	"math"
	"strconv"
	"testing"
)

// roundTrips checks Format for run-diff. Text preserves the sign of zero,
// but does not distinguish the different bit patterns of NaN.
func roundTrips(x float64, s string) bool {
	v, err := strconv.ParseFloat(s, 64)
	return err == nil && (math.Float64bits(v) == math.Float64bits(x) || (math.IsNaN(v) && math.IsNaN(x)))
}

func TestParse(t *testing.T) {
	if v, ok := Parse("2.5"); !ok || v != 2.5 {
		t.Errorf("Parse = %v, %v", v, ok)
	}
	if _, ok := Parse("x"); ok {
		t.Error("Parse(x) is a number")
	}
	if got := ParseOr("1e3", 7); got != 1000 {
		t.Errorf("ParseOr = %v", got)
	}
	if got := ParseOr("", 7); got != 7 {
		t.Errorf("ParseOr(\"\") = %v", got)
	}
	if Check("1") != nil || Check("a") != ErrNotNumber {
		t.Error("Check")
	}
}
