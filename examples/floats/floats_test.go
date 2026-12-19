package floats

import (
	"math"
	"testing"
)

func TestArithmetic(t *testing.T) {
	if got := Celsius(100).Fahrenheit(); got != 212 {
		t.Errorf("Fahrenheit = %v", got)
	}
	if got := Dist(Point{0, 0}, Point{3, 4}); got != 5 {
		t.Errorf("Dist = %v", got)
	}
	if got := Mean([]float64{1, 2, 6}); got != 3 {
		t.Errorf("Mean = %v", got)
	}
	if got := Mean(nil); got != 0 {
		t.Errorf("Mean(nil) = %v", got)
	}
	if got := Percent(1, 4); got != 25 {
		t.Errorf("Percent = %v", got)
	}
	if got := Percent(1, 0); got != 0 {
		t.Errorf("Percent(1, 0) = %v", got)
	}
}

func TestClassify(t *testing.T) {
	for _, c := range []struct {
		x    float64
		want int
	}{{math.NaN(), 0}, {math.Inf(1), 1}, {math.Inf(-1), -1}, {-1, -2}, {0, 2}, {math.Copysign(0, -1), 2}, {7, 3}} {
		if got := Classify(c.x); got != c.want {
			t.Errorf("Classify(%v) = %d, want %d", c.x, got, c.want)
		}
	}
}

func TestRoundClamp(t *testing.T) {
	if got := Round(2.5); got != 3 {
		t.Errorf("Round(2.5) = %d", got)
	}
	if got := Round(-2.5); got != -2 {
		t.Errorf("Round(-2.5) = %d", got)
	}
	if got := Round(math.NaN()); got != 0 {
		t.Errorf("Round(NaN) = %d", got)
	}
	if got := Clamp(5, 1, 3); got != 3 {
		t.Errorf("Clamp = %v", got)
	}
	if got := NaNToZero(math.NaN()); got != 0 {
		t.Errorf("NaNToZero = %v", got)
	}
}

func TestSingle(t *testing.T) {
	if got := Halve(3); got != 1.5 {
		t.Errorf("Halve = %v", got)
	}
	if got := Widen(0.1); got == 0.1 {
		t.Errorf("Widen(0.1) is exactly 0.1: float32 lost no digits")
	}
	if got := Narrow(0.1); got != float32(0.1) {
		t.Errorf("Narrow = %v", got)
	}
	if got := Scale(1.5, 200); got != 300 {
		t.Errorf("Scale = %v", got)
	}
}

func TestFormatLimits(t *testing.T) {
	if got := Format(3.14159); got != "3.14" {
		t.Errorf("Format = %q", got)
	}
	if got := Limits(0); got != math.MaxFloat64 {
		t.Errorf("Limits(0) = %v", got)
	}
	if got := Limits(-1); !math.IsInf(got, -1) {
		t.Errorf("Limits(-1) = %v", got)
	}
	if got := Total([]float64{0.5}, 4); got != 6.5 {
		t.Errorf("Total = %v", got)
	}
}

func TestMathFunctions(t *testing.T) {
	if Trunc(-2.7) != -2 || RoundHalf(-2.5) != -3 || Remainder(-7.5, 2) != -1.5 || Larger(1, 2) != 2 || Smaller(1, 2) != 1 {
		t.Error("a math function gives a wrong value")
	}
	if !math.Signbit(Smaller(0, math.Copysign(0, -1))) {
		t.Error("Smaller(+0, -0) must be -0")
	}
	if !math.IsNaN(Larger(math.NaN(), 1)) || Larger(math.NaN(), math.Inf(1)) != math.Inf(1) {
		t.Error("Larger and NaN")
	}
	if ClampInt(1<<40) != math.MaxInt32 || ClampInt(-1<<40) != math.MinInt32 || ClampInt(5) != 5 {
		t.Error("ClampInt")
	}
	if !Big(math.MaxInt64) || Big(0) {
		t.Error("Big")
	}
	if Bits(1) != 0x3ff0000000000000 || FromBits(0x3ff0000000000000) != 1 {
		t.Error("Bits")
	}
	if Bits(math.Copysign(0, -1)) != 0x8000000000000000 {
		t.Error("Bits(-0)")
	}
	if Bits32(1) != 0x3f800000 || FromBits32(0x3f800000) != 1 {
		t.Error("Bits32")
	}
}

func TestSign(t *testing.T) {
	if !Negative(math.Copysign(0, -1)) || Negative(0) || !Negative(-2) {
		t.Error("Negative")
	}
	if WithSign(3, -1) != -3 || WithSign(-3, 1) != 3 || !math.Signbit(WithSign(0, -5)) {
		t.Error("WithSign")
	}
}

func TestSplit(t *testing.T) {
	if f, e := Split(8); f != 0.5 || e != 4 {
		t.Errorf("Split(8) = %v, %v", f, e)
	}
	if TimesPow2(0.5, 4) != 8 || TimesPow2(1, -1075) != 0 || TimesPow2(3, -1075) != 1e-323 || TimesPow2(1, -1074) != 5e-324 {
		t.Error("TimesPow2")
	}
	if i, f := Parts(-2.5); i != -2 || f != -0.5 {
		t.Errorf("Parts(-2.5) = %v, %v", i, f)
	}
}

func TestNext(t *testing.T) {
	if Next(1, 2) != 1.0000000000000002 || Next(0, -1) != -5e-324 {
		t.Error("Next")
	}
	if Excess(3, 1) != 2 || Excess(1, 3) != 0 {
		t.Error("Excess")
	}
	if f, i := Exponent(8); f != 3 || i != 3 {
		t.Errorf("Exponent(8) = %v, %v", f, i)
	}
	if f, i := Exponent(0); !math.IsInf(f, -1) || i != math.MinInt32 {
		t.Errorf("Exponent(0) = %v, %v", f, i)
	}
}

func TestRemMulAdd(t *testing.T) {
	if Rem(5, 3) != -1 || Rem(7, 2) != -1 || Rem(9, 2) != 1 || !math.IsNaN(Rem(1, 0)) || Rem(-3, math.Inf(1)) != -3 {
		t.Error("Rem")
	}
	if MulAdd(0.1, 10, -1) != 5.551115123125783e-17 || MulAdd(2, 3, 4) != 10 || !math.Signbit(MulAdd(-1e-300, 1e-300, 0)) {
		t.Error("MulAdd")
	}
}
