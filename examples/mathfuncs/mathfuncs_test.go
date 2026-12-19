package mathfuncs

import (
	"math"
	"testing"
)

func TestCompound(t *testing.T) {
	if got := Compound(100, 0.5, 2); got != 225 {
		t.Errorf("Compound = %v, want 225", got)
	}
}

func TestDecibels(t *testing.T) {
	if got := Decibels(100); math.Abs(got-20) > 1e-9 {
		t.Errorf("Decibels(100) = %v", got)
	}
	if Decibels(-1) != 0 || Decibels(math.NaN()) != 0 {
		t.Error("Decibels of a value that is not positive must be 0")
	}
}

func TestBits(t *testing.T) {
	for n, want := range map[int]int{0: 0, 1: 1, 2: 2, 3: 2, 255: 8, 256: 9} {
		if got := Bits(n); got != want {
			t.Errorf("Bits(%d) = %d, want %d", n, got, want)
		}
	}
}

func TestGrowth(t *testing.T) {
	a, b := Growth(0)
	if a != 0 || b != 0 {
		t.Errorf("Growth(0) = %v, %v", a, b)
	}
}

func TestScaleStep(t *testing.T) {
	if y, r := Scale(2.5, 0); y != 2.5 || r != 2 {
		t.Error("Scale", y, r)
	}
	if y, r := Scale(3.5, 1); y != 35 || r != 35 {
		t.Error("Scale", y, r)
	}
	if y, _ := Scale(1, 400); !math.IsInf(y, 1) {
		t.Error("Scale inf")
	}
	if Step32(1, 2) != 1.0000001 || Step32(0, -1) != -math.SmallestNonzeroFloat32 {
		t.Error("Step32")
	}
	if v := Special(0.5, 2); len(v) != 15 || v[6] != 1 {
		t.Error("Special", v)
	}
}
