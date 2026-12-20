// Package funcs has function literals and function values, and the library
// functions that take them, for go2lean issue #45.
package funcs

import (
	"cmp"
	"slices"
	"sort"
)

// Person is a record to sort.
type Person struct {
	Name string
	Age  int
}

// Twice calls f two times. The caller must give an f that does not panic.
//
//lean:requires forall y int :: returns(f(y))
//lean:ensures result == f(f(x))
func Twice(f func(int) int, x int) int {
	return f(f(x))
}

// Map gives f of each element. The contract uses facts about f: it returns
// for each argument, and the result at i is f(a[i]).
//
//lean:requires forall y int :: returns(f(y))
//lean:ensures len(result) == len(a)
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> result[i] == f(a[i])
func Map(f func(int) int, a []int) []int {
	out := make([]int, len(a))
	//lean:invariant 0 <= i && i <= len(a) && len(out) == len(a)
	//lean:invariant forall k int :: 0 <= k && k < i ==> out[k] == f(a[k])
	//lean:decreases len(a) - i
	for i := 0; i < len(a); i++ {
		out[i] = f(a[i])
	}
	return out
}

// AddAll adds n to each element. The function literal uses n, a parameter
// that nothing changes.
//
//lean:ensures len(result) == len(a)
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> result[i] == a[i] + n
//lean:requires forall i int :: 0 <= i && i < len(a) ==> a[i] + n < 9223372036854775807 && a[i] + n >= -9223372036854775808
func AddAll(a []int, n int) []int {
	return Map(func(x int) int { return x + n }, a)
}

// Adder returns a function that adds n. A contract cannot say what the
// returned function does, so a proof of a caller cannot use it.
//
//lean:weak a contract cannot say what the returned function does, so it says nothing of the result
func Adder(n int) func(int) int {
	return func(x int) int { return x + n }
}

// CountAbove counts the elements that are more than t, with a function
// literal that a variable holds.
//
//lean:ensures 0 <= result && result <= len(a)
//lean:ensures (forall i int :: 0 <= i && i < len(a) ==> a[i] <= t) ==> result == 0
//lean:ensures (forall i int :: 0 <= i && i < len(a) ==> a[i] > t) ==> result == len(a)
func CountAbove(a []int, t int) int {
	above := func(x int) bool { return x > t }
	n := 0
	//lean:invariant 0 <= n && n <= i && i <= len(a)
	//lean:invariant (forall k int :: 0 <= k && k < i ==> a[k] <= t) ==> n == 0
	//lean:invariant (forall k int :: 0 <= k && k < i ==> a[k] > t) ==> n == i
	//lean:decreases len(a) - i
	for i := 0; i < len(a); i++ {
		if above(a[i]) {
			n++
		}
	}
	return n
}

// SortByAge sorts the people by age. The less function reads the slice only
// as people[i] and people[j].
//
//lean:ensures len(people) == len(old(people)) && perm(people, old(people))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age <= people[q].Age
func SortByAge(people []Person) {
	sort.Slice(people, func(i, j int) bool { return people[i].Age < people[j].Age })
}

// SortStableByAge sorts by age, and keeps the order of people of the same
// age.
//
//lean:ensures len(people) == len(old(people)) && perm(people, old(people))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age <= people[q].Age
func SortStableByAge(people []Person) {
	sort.SliceStable(people, func(i, j int) bool { return people[i].Age < people[j].Age })
}

// byAge is a sort.Interface in the standard form. go2lean translates the type
// and its methods, as it does for each named type. sort.Sort(byAge(people)) is
// a sort of the people with the function Less.
type byAge []Person

func (a byAge) Len() int { return len(a) }

//lean:requires 0 <= i && i < len(a) && 0 <= j && j < len(a)
func (a byAge) Swap(i, j int) { a[i], a[j] = a[j], a[i] }

//lean:requires 0 <= i && i < len(a) && 0 <= j && j < len(a)
//lean:ensures result == (a[i].Age < a[j].Age)
func (a byAge) Less(i, j int) bool { return a[i].Age < a[j].Age }

// byOldest sorts the oldest first.
type byOldest []Person

func (a byOldest) Len() int { return len(a) }

//lean:requires 0 <= i && i < len(a) && 0 <= j && j < len(a)
func (a byOldest) Swap(i, j int) { a[i], a[j] = a[j], a[i] }

//lean:requires 0 <= i && i < len(a) && 0 <= j && j < len(a)
//lean:ensures result == (a[j].Age < a[i].Age)
func (a byOldest) Less(i, j int) bool {
	return a[j].Age < a[i].Age
}

// SortPeople sorts the people by age with sort.Sort.
//
//lean:ensures len(people) == len(old(people)) && perm(people, old(people))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age <= people[q].Age
func SortPeople(people []Person) {
	sort.Sort(byAge(people))
}

// SortPeopleOldest puts the oldest first with sort.Stable, and keeps the
// order of people of the same age.
//
//lean:ensures len(people) == len(old(people)) && perm(people, old(people))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age >= people[q].Age
func SortPeopleOldest(people []Person) {
	sort.Stable(byOldest(people))
}

// SortPeopleReverse puts the oldest first with sort.Reverse of byAge.
//
//lean:ensures len(people) == len(old(people)) && perm(people, old(people))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age >= people[q].Age
func SortPeopleReverse(people []Person) {
	sort.Sort(sort.Reverse(byAge(people)))
}

// SortIntSlice sorts with sort.IntSlice.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q]
func SortIntSlice(a []int) {
	sort.Sort(sort.IntSlice(a))
}

// SortIntSliceDesc sorts in decreasing order with sort.Reverse.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] >= a[q]
func SortIntSliceDesc(a []int) {
	sort.Stable(sort.Reverse(sort.IntSlice(a)))
}

// SortStringSlice sorts the names with sort.StringSlice.
//
//lean:ensures len(names) == len(old(names)) && perm(names, old(names))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(names) ==> names[p] <= names[q]
func SortStringSlice(names []string) {
	sort.Sort(sort.StringSlice(names))
}

// PeopleSorted is sort.IsSorted of byAge.
//
//lean:ensures result == (forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age <= people[q].Age)
func PeopleSorted(people []Person) bool {
	return sort.IsSorted(byAge(people))
}

// IntsSortedDesc is sort.IsSorted of sort.Reverse(sort.IntSlice(a)).
//
//lean:ensures result == (forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] >= a[q])
func IntsSortedDesc(a []int) bool {
	return sort.IsSorted(sort.Reverse(sort.IntSlice(a)))
}

// SortDesc sorts in decreasing order.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] >= a[q]
func SortDesc(a []int) {
	slices.SortFunc(a, func(x, y int) int { return cmp.Compare(y, x) })
}

// SortStableDesc sorts in decreasing order, and keeps the order of equal
// elements.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] >= a[q]
func SortStableDesc(a []int) {
	slices.SortStableFunc(a, func(x, y int) int { return cmp.Compare(y, x) })
}

// FirstAtLeast gives the first index where a is at least x, or len(a), for a
// sorted a.
//
//lean:requires forall i, j int :: 0 <= i && i <= j && j < len(a) ==> a[i] <= a[j]
//lean:ensures 0 <= result && result <= len(a)
//lean:ensures forall k int :: 0 <= k && k < result ==> a[k] < x
//lean:ensures result < len(a) ==> a[result] >= x
func FirstAtLeast(a []int, x int) int {
	return sort.Search(len(a), func(i int) bool { return a[i] >= x })
}

// HasNegative tells if a has a negative element.
//
//lean:ensures result == exists i int :: 0 <= i && i < len(a) && a[i] < 0
func HasNegative(a []int) bool {
	return slices.ContainsFunc(a, func(x int) bool { return x < 0 })
}

// FirstNegative gives the index of the first negative element, or -1.
//
//lean:ensures -1 <= result && result < len(a)
//lean:ensures forall i int :: 0 <= i && i < result ==> a[i] >= 0
//lean:ensures result >= 0 ==> a[result] < 0
//lean:ensures result == -1 ==> (forall i int :: 0 <= i && i < len(a) ==> a[i] >= 0)
func FirstNegative(a []int) int {
	return slices.IndexFunc(a, func(x int) bool { return x < 0 })
}

// KeepNonNegative gives a copy of a without the negative elements.
//
//lean:ensures len(result) <= len(a)
//lean:ensures forall i int :: 0 <= i && i < len(result) ==> result[i] >= 0
//lean:ensures forall i int :: 0 <= i && i < len(a) && a[i] >= 0 ==> (exists j int :: 0 <= j && j < len(result) && result[j] == a[i])
func KeepNonNegative(a []int) []int {
	v := slices.Clone(a)
	v = slices.DeleteFunc(v, func(x int) bool { return x < 0 })
	return v
}

// FirstNegativeIndex has a function literal that a call runs at once, with a
// loop and a return in it. A contract cannot say what the function literal
// gives, so this function has no postcondition: the proof shows that it does
// not panic and that its loop ends.
//
//lean:weak a contract cannot say what the function literal gives: the proof does not carry the loop invariants out of the literal, so the contract says nothing of the result
func FirstNegativeIndex(a []int) int {
	return func() int {
		//lean:invariant 0 <= i && i <= len(a)
		//lean:decreases len(a) - i
		for i := 0; i < len(a); i++ {
			if a[i] < 0 {
				return i
			}
		}
		return -1
	}()
}

// LastIndex uses the loop variable in a function literal. Go 1.22 makes a new
// variable i for each iteration, so each function gives the i of its own
// iteration.
//
//lean:ensures len(a) == 0 ==> result == 0
//lean:ensures len(a) > 0 ==> result == len(a) - 1
func LastIndex(a []int) int {
	last := 0
	//lean:invariant 0 <= i && i <= len(a)
	//lean:invariant i == 0 ==> last == 0
	//lean:invariant i > 0 ==> last == i - 1
	//lean:decreases len(a) - i
	for i := 0; i < len(a); i++ {
		get := func() int { return i }
		last = get()
	}
	return last
}

// Compose calls g after f.
//
//lean:requires forall y int :: returns(f(y)) && returns(g(y))
//lean:ensures result == g(f(x))
func Compose(f, g func(int) int, x int) int {
	return g(f(x))
}

// Double is a function that is used as a value.
//
//lean:ensures -4611686018427387904 <= x && x <= 4611686018427387903 ==> result == 2 * x
func Double(x int) int {
	return x + x
}

// DoubleTwice uses a named function as a value.
//
//lean:requires x <= 1000 && x >= -1000
//lean:ensures result == 4 * x
func DoubleTwice(x int) int {
	return Twice(Double, x)
}

// DoubleThenInc calls Compose with a named function and a function literal.
//
//lean:requires x <= 1000 && x >= -1000
//lean:ensures result == 2 * x + 1
func DoubleThenInc(x int) int {
	return Compose(Double, func(y int) int { return y + 1 }, x)
}

// Oldest is slices.MaxFunc: a person of the largest age.
//
//lean:requires len(people) > 0
//lean:ensures exists i int :: 0 <= i && i < len(people) && people[i].Age == result.Age
//lean:ensures forall i int :: 0 <= i && i < len(people) ==> people[i].Age <= result.Age
func Oldest(people []Person) Person {
	return slices.MaxFunc(people, func(a, b Person) int { return cmp.Compare(a.Age, b.Age) })
}

// Youngest is slices.MinFunc: a person of the smallest age.
//
//lean:requires len(people) > 0
//lean:ensures exists i int :: 0 <= i && i < len(people) && people[i].Age == result.Age
//lean:ensures forall i int :: 0 <= i && i < len(people) ==> result.Age <= people[i].Age
func Youngest(people []Person) Person {
	return slices.MinFunc(people, func(a, b Person) int { return cmp.Compare(a.Age, b.Age) })
}

// IsSortedDesc is slices.IsSortedFunc: a is in decreasing order.
//
//lean:ensures result == (forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] >= a[q])
func IsSortedDesc(a []int) bool {
	return slices.IsSortedFunc(a, func(x, y int) int { return cmp.Compare(y, x) })
}

// HasAges is slices.EqualFunc: the ages of the people are ages.
//
//lean:ensures result == (len(people) == len(ages) && (forall i int :: 0 <= i && i < len(people) ==> people[i].Age == ages[i]))
func HasAges(people []Person, ages []int) bool {
	return slices.EqualFunc(people, ages, func(p Person, n int) bool { return p.Age == n })
}

// CompareAges is slices.CompareFunc on the ages.
//
//lean:ensures -1 <= result && result <= 1
//lean:ensures (result == 0) == (len(a) == len(b) && (forall i int :: 0 <= i && i < len(a) ==> a[i].Age == b[i].Age))
func CompareAges(a, b []Person) int {
	return slices.CompareFunc(a, b, func(p, q Person) int { return cmp.Compare(p.Age, q.Age) })
}

// OnePerAge is slices.CompactFunc: one person of each run of equal ages.
//
//lean:ensures len(result) <= len(people)
//lean:ensures len(people) > 0 ==> len(result) > 0 && result[0].Name == people[0].Name
//lean:ensures len(people) == 0 ==> len(result) == 0
//lean:ensures len(people) == 2 && people[0].Age == people[1].Age ==> len(result) == 1
//lean:ensures forall i int :: 0 < i && i < len(people) && people[i].Age != people[i-1].Age ==> (exists j int :: 0 <= j && j < len(result) && result[j] == people[i])
func OnePerAge(people []Person) []Person {
	v := slices.Clone(people)
	v = slices.CompactFunc(v, func(p, q Person) bool { return p.Age == q.Age })
	return v
}

// FindAge is slices.BinarySearchFunc on people sorted by age.
//
//lean:requires forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age <= people[q].Age
//lean:ensures 0 <= result0 && result0 <= len(people)
//lean:ensures result1 == (result0 < len(people) && people[result0].Age == age)
//lean:ensures forall k int :: 0 <= k && k < result0 ==> people[k].Age < age
//lean:ensures forall k int :: result0 <= k && k < len(people) ==> people[k].Age >= age
func FindAge(people []Person, age int) (int, bool) {
	return slices.BinarySearchFunc(people, age, func(p Person, t int) int { return cmp.Compare(p.Age, t) })
}

// AgesSorted is sort.SliceIsSorted: the people are in increasing order of age.
//
//lean:ensures result == (forall p, q int :: 0 <= p && p <= q && q < len(people) ==> people[p].Age <= people[q].Age)
func AgesSorted(people []Person) bool {
	return sort.SliceIsSorted(people, func(i, j int) bool { return people[i].Age < people[j].Age })
}

// FindAt is sort.Find on a sorted slice.
//
//lean:requires forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q]
//lean:ensures 0 <= result0 && result0 <= len(a)
//lean:ensures result1 == (result0 < len(a) && a[result0] == x)
//lean:ensures forall k int :: 0 <= k && k < result0 ==> a[k] < x
func FindAt(a []int, x int) (int, bool) {
	return sort.Find(len(a), func(i int) int { return cmp.Compare(x, a[i]) })
}
