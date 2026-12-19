package wordcount

import "testing"

func TestCount(t *testing.T) {
	got := Count([]string{"a", "b", "a"})
	if len(got) != 2 || got["a"] != 2 || got["b"] != 1 {
		t.Errorf("Count = %v", got)
	}
	if Total(got) != 3 {
		t.Errorf("Total = %d", Total(got))
	}
}

func TestStock(t *testing.T) {
	s := Stock{Name: "héllo", Counts: map[string]int{"a": 2, "b": 3, "c": -1}}
	if got := StockTotal(s); got != 5 {
		t.Errorf("StockTotal = %d", got)
	}
	if got := NameRunes(s); got != 4 {
		t.Errorf("NameRunes = %d", got)
	}
}

func TestEmptyIndex(t *testing.T) {
	if m := EmptyIndex([]string{"a"}, -5); m == nil || len(m) != 0 {
		t.Errorf("EmptyIndex = %v", m)
	}
}
