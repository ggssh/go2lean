package collections

import (
	"maps"
	"slices"
	"testing"
)

func TestSort(t *testing.T) {
	names := []string{"b", "a", "é", "B", ""}
	SortNames(names)
	if want := []string{"", "B", "a", "b", "é"}; !slices.Equal(names, want) {
		t.Errorf("SortNames = %q, want %q", names, want)
	}
	a := []int8{3, -128, 127, 0, 3}
	SortBytes(a)
	if want := []int8{-128, 0, 3, 3, 127}; !slices.Equal(a, want) {
		t.Errorf("SortBytes = %v, want %v", a, want)
	}
}

func TestCloneSet(t *testing.T) {
	a := []int{1, 2, 3}
	b := CloneSet(a, 9)
	if !slices.Equal(a, []int{1, 2, 3}) || !slices.Equal(b, []int{9, 2, 3}) {
		t.Errorf("CloneSet: a = %v, b = %v", a, b)
	}
}

func TestInsertDelete(t *testing.T) {
	if got := InsertAt([]int{1, 2}, 1, 7); !slices.Equal(got, []int{1, 7, 2}) {
		t.Errorf("InsertAt = %v", got)
	}
	if got := InsertAll([]int{1, 2}, 2, []int{3, 4}); !slices.Equal(got, []int{1, 2, 3, 4}) {
		t.Errorf("InsertAll = %v", got)
	}
	if got := DeleteRange([]int{1, 2, 3, 4}, 1, 3); !slices.Equal(got, []int{1, 4}) {
		t.Errorf("DeleteRange = %v", got)
	}
	if got := Pad([]int{5}, 1, 9); !slices.Equal(got, []int{1, 5, 9}) {
		t.Errorf("Pad = %v", got)
	}
}

// TestDeleteZeroes shows why the translator permits slices.Delete only as
// v = slices.Delete(v, …): Go writes zero values after the new length, so
// a second name for the old slice sees them.
func TestDeleteZeroes(t *testing.T) {
	a := []int{1, 2, 3}
	b := slices.Delete(a, 0, 1)
	if !slices.Equal(b, []int{2, 3}) || !slices.Equal(a, []int{2, 3, 0}) {
		t.Errorf("a = %v, b = %v", a, b)
	}
}

func TestMaps(t *testing.T) {
	if CloneMap(nil, "k") != nil {
		t.Error("CloneMap(nil) != nil")
	}
	dst := map[string]int{"a": 1, "b": 2}
	Merge(dst, map[string]int{"b": 3, "c": 4}, "b")
	if want := map[string]int{"a": 1, "b": 3, "c": 4}; !maps.Equal(dst, want) {
		t.Errorf("Merge = %v, want %v", dst, want)
	}
	if !SameMap(nil, map[string]int{}, "a") || SameMap(dst, map[string]int{"a": 1}, "a") {
		t.Error("SameMap")
	}
	if !SameKeys(map[string]int{"a": 1}, map[string]bool{"a": false}, "a") || SameKeys(map[string]int{"a": 1}, map[string]bool{"b": true}, "a") {
		t.Error("SameKeys")
	}
	m := map[string]int{"a": -1, "b": 0, "c": 2}
	PruneNegative(m, "a")
	if want := map[string]int{"b": 0, "c": 2}; !maps.Equal(m, want) {
		t.Errorf("PruneNegative = %v, want %v", m, want)
	}
}

func TestCmp(t *testing.T) {
	if CompareNames("a", "b") != -1 || CompareNames("b", "b") != 0 || CompareInts(2, 1) != 1 {
		t.Error("Compare")
	}
	if NameOr("", "x") != "x" || NameOr("y", "x") != "y" {
		t.Error("NameOr")
	}
	if PortOr(0, 0) != 80 || PortOr(0, 8080) != 8080 || PortOr(1, 8080) != 1 {
		t.Error("PortOr")
	}
	if IndexOf([]int{4, 5, 5}, 5) != 1 || IndexOf(nil, 5) != -1 {
		t.Error("IndexOf")
	}
}

func TestReplaceGrowClip(t *testing.T) {
	if got := ReplaceRange([]int{1, 2, 3, 4}, 1, 3); !slices.Equal(got, []int{1, 7, 8, 4}) {
		t.Errorf("ReplaceRange = %v", got)
	}
	if got := Grow([]int{1, 2}); !slices.Equal(got, []int{1, 2}) {
		t.Errorf("Grow = %v", got)
	}
	if got := ClipFirst([]int{5, 6}); got != 7 {
		t.Errorf("ClipFirst = %d", got)
	}
	if !Less(1, 2) || Less(2, 2) {
		t.Errorf("Less")
	}
}

func TestSeqs(t *testing.T) {
	m := map[int]int{3: 30, 1: 10, 2: 20}
	if got := SortedKeys(m); !slices.Equal(got, []int{1, 2, 3}) {
		t.Errorf("SortedKeys = %v", got)
	}
	if got := SortedKeys(nil); len(got) != 0 {
		t.Errorf("SortedKeys(nil) = %v", got)
	}
	if got := KeyCount(map[string]int{"a": 1, "b": 2}); got != 2 {
		t.Errorf("KeyCount = %d", got)
	}
	if got := SortedValues(map[string]int{"a": 2, "b": 1, "c": 2}); !slices.Equal(got, []int{1, 2, 2}) {
		t.Errorf("SortedValues = %v", got)
	}
	if got := ValueCount(map[int]string{1: "x", 2: "x"}); got != 2 {
		t.Errorf("ValueCount = %d", got)
	}
	a := []int{3, 1, 2}
	if got := SortedCopy(a); !slices.Equal(got, []int{1, 2, 3}) || !slices.Equal(a, []int{3, 1, 2}) {
		t.Errorf("SortedCopy = %v, a = %v", got, a)
	}
	if got := CopyAll([]string{"x", "y"}); !slices.Equal(got, []string{"x", "y"}) {
		t.Errorf("CopyAll = %v", got)
	}
}

func TestSortedFuncs(t *testing.T) {
	if got := KeysByValue(map[string]int{"a": 2, "b": 1, "c": 2}); !slices.Equal(got, []string{"b", "a", "c"}) {
		t.Errorf("KeysByValue = %v", got)
	}
	if got := ValuesDesc(map[int]int{1: 5, 2: 7, 3: 5}); !slices.Equal(got, []int{7, 5, 5}) {
		t.Errorf("ValuesDesc = %v", got)
	}
	if got := Descending([]int{1, 3, 2}); !slices.Equal(got, []int{3, 2, 1}) {
		t.Errorf("Descending = %v", got)
	}
}
