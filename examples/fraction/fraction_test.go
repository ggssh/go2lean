package fraction

import "testing"

func TestReduce(t *testing.T) {
	if n, d := Reduce(6, 8); n != 3 || d != 4 {
		t.Errorf("Reduce(6, 8) = %d/%d", n, d)
	}
	if n, d := Reduce(0, 5); n != 0 || d != 1 {
		t.Errorf("Reduce(0, 5) = %d/%d", n, d)
	}
}

func TestShared(t *testing.T) {
	if g := Shared(6, 8); g != 2 {
		t.Errorf("Shared(6, 8) = %d", g)
	}
	if g := Shared(0, 5); g != 5 {
		t.Errorf("Shared(0, 5) = %d", g)
	}
}
