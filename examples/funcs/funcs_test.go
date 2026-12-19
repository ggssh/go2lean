package funcs

import (
	"slices"
	"testing"
)

func TestHigherOrder(t *testing.T) {
	if got := Twice(func(x int) int { return x * 3 }, 2); got != 18 {
		t.Errorf("Twice = %d", got)
	}
	if got := Map(func(x int) int { return -x }, []int{1, -2, 3}); !slices.Equal(got, []int{-1, 2, -3}) {
		t.Errorf("Map = %v", got)
	}
	if got := AddAll([]int{1, 2}, 10); !slices.Equal(got, []int{11, 12}) {
		t.Errorf("AddAll = %v", got)
	}
	if got := Adder(5)(1); got != 6 {
		t.Errorf("Adder = %d", got)
	}
	if got := CountAbove([]int{1, 5, 7, 2}, 2); got != 2 {
		t.Errorf("CountAbove = %d", got)
	}
	if got := DoubleTwice(3); got != 12 {
		t.Errorf("DoubleTwice = %d", got)
	}
	if got := DoubleThenInc(3); got != 7 {
		t.Errorf("DoubleThenInc = %d", got)
	}
	if got := FirstNegativeIndex([]int{1, 2, -3, -4}); got != 2 {
		t.Errorf("FirstNegativeIndex = %d", got)
	}
	if got := LastIndex([]int{9, 9, 9}); got != 2 {
		t.Errorf("LastIndex = %d", got)
	}
}

func TestSorts(t *testing.T) {
	people := []Person{{"a", 30}, {"b", 20}, {"c", 30}, {"d", 10}}
	SortStableByAge(people)
	want := []Person{{"d", 10}, {"b", 20}, {"a", 30}, {"c", 30}}
	if !slices.Equal(people, want) {
		t.Errorf("SortStableByAge = %v", people)
	}
	SortByAge(people)
	if people[0].Age != 10 || people[3].Age != 30 {
		t.Errorf("SortByAge = %v", people)
	}
	SortPeopleOldest(people)
	if want := []Person{{"a", 30}, {"c", 30}, {"b", 20}, {"d", 10}}; !slices.Equal(people, want) {
		t.Errorf("SortPeopleOldest = %v", people)
	}
	SortPeople(people)
	if people[0].Age != 10 || people[1].Age != 20 || people[3].Age != 30 {
		t.Errorf("SortPeople = %v", people)
	}
	SortPeopleReverse(people)
	if people[0].Age != 30 || people[1].Age != 30 || people[2].Age != 20 || people[3].Age != 10 {
		t.Errorf("SortPeopleReverse = %v", people)
	}
	if PeopleSorted(people) {
		t.Errorf("PeopleSorted(%v) = true", people)
	}
	SortPeople(people)
	if !PeopleSorted(people) {
		t.Errorf("PeopleSorted(%v) = false", people)
	}
	b := []int{3, 1, 2, 3}
	SortIntSlice(b)
	if !slices.Equal(b, []int{1, 2, 3, 3}) || IntsSortedDesc(b) {
		t.Errorf("SortIntSlice = %v", b)
	}
	SortIntSliceDesc(b)
	if !slices.Equal(b, []int{3, 3, 2, 1}) || !IntsSortedDesc(b) {
		t.Errorf("SortIntSliceDesc = %v", b)
	}
	names := []string{"b", "c", "a"}
	SortStringSlice(names)
	if !slices.Equal(names, []string{"a", "b", "c"}) {
		t.Errorf("SortStringSlice = %v", names)
	}
	a := []int{3, 1, 2, 3}
	SortDesc(a)
	if !slices.Equal(a, []int{3, 3, 2, 1}) {
		t.Errorf("SortDesc = %v", a)
	}
	SortStableDesc(a)
	if !slices.Equal(a, []int{3, 3, 2, 1}) {
		t.Errorf("SortStableDesc = %v", a)
	}
}

func TestSearches(t *testing.T) {
	a := []int{1, 3, 5, 7}
	for x, want := range map[int]int{0: 0, 1: 0, 2: 1, 7: 3, 8: 4} {
		if got := FirstAtLeast(a, x); got != want {
			t.Errorf("FirstAtLeast(%d) = %d, want %d", x, got, want)
		}
	}
	if !HasNegative([]int{1, -1}) || HasNegative([]int{1, 2}) || HasNegative(nil) {
		t.Error("HasNegative")
	}
	if FirstNegative([]int{1, -1, -2}) != 1 || FirstNegative([]int{1}) != -1 {
		t.Error("FirstNegative")
	}
	if got := KeepNonNegative([]int{1, -1, 2, -2, 0}); !slices.Equal(got, []int{1, 2, 0}) {
		t.Errorf("KeepNonNegative = %v", got)
	}
}

func TestSlicesFuncs(t *testing.T) {
	people := []Person{{"a", 30}, {"b", 20}, {"c", 30}, {"d", 10}}
	if got := Oldest(people); got.Name != "a" {
		t.Errorf("Oldest = %v", got)
	}
	if got := Youngest(people); got.Name != "d" {
		t.Errorf("Youngest = %v", got)
	}
	if !IsSortedDesc([]int{3, 3, 1}) || IsSortedDesc([]int{1, 2}) {
		t.Errorf("IsSortedDesc")
	}
	if !HasAges(people, []int{30, 20, 30, 10}) || HasAges(people, []int{30}) {
		t.Errorf("HasAges")
	}
	if got := CompareAges(people[:2], people[:1]); got != 1 {
		t.Errorf("CompareAges = %d", got)
	}
	if got := OnePerAge([]Person{{"a", 1}, {"b", 1}, {"c", 2}, {"d", 1}}); len(got) != 3 || got[0].Name != "a" || got[2].Name != "d" {
		t.Errorf("OnePerAge = %v", got)
	}
	sorted := []Person{{"d", 10}, {"b", 20}, {"a", 30}, {"c", 30}}
	if i, ok := FindAge(sorted, 30); i != 2 || !ok {
		t.Errorf("FindAge = %d, %v", i, ok)
	}
	if i, ok := FindAge(sorted, 25); i != 2 || ok {
		t.Errorf("FindAge = %d, %v", i, ok)
	}
}

func TestSortFind(t *testing.T) {
	if !AgesSorted([]Person{{"a", 1}, {"b", 1}, {"c", 2}}) || AgesSorted([]Person{{"a", 2}, {"b", 1}}) {
		t.Errorf("AgesSorted")
	}
	if i, ok := FindAt([]int{1, 3, 3, 5}, 3); i != 1 || !ok {
		t.Errorf("FindAt = %d, %v", i, ok)
	}
	if i, ok := FindAt([]int{1, 3, 5}, 4); i != 2 || ok {
		t.Errorf("FindAt = %d, %v", i, ok)
	}
}
