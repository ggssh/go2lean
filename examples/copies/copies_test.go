package copies

import (
	"slices"
	"testing"
)

func TestCopies(t *testing.T) {
	dst := make([]int, 3)
	if n := Fill(dst, []int{1, 2, 3, 4}); n != 3 || !slices.Equal(dst, []int{1, 2, 3}) {
		t.Errorf("Fill = %d %v", n, dst)
	}
	if got := Text("hello"); got != 4 {
		t.Errorf("Text = %d", got)
	}
	xs := []int{1, 2, 3}
	if n := Shift(xs); n != 2 || !slices.Equal(xs, []int{1, 1, 2}) {
		t.Errorf("Shift = %d %v", n, xs)
	}
}
