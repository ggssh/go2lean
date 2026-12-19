// Package collections calls the sort, slices, maps and cmp functions that
// go2lean has models of (lean/Go2Lean/Slices.lean), for go2lean issue #42.
// The differential test runs these functions in Go and in Lean, so it
// compares each model with Go.
package collections

import (
	"cmp"
	"maps"
	"slices"
	"sort"
)

// SortNames is sort.Strings.
//
//lean:ensures len(names) == len(old(names)) && perm(names, old(names))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(names) ==> names[p] <= names[q]
func SortNames(names []string) {
	sort.Strings(names)
}

// SortInts is slices.Sort on []int.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q]
func SortInts(a []int) {
	slices.Sort(a)
}

// SortBytes is slices.Sort on []int8, a type of 8 bits with a sign.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q]
func SortBytes(a []int8) {
	slices.Sort(a)
}

// SortAll sorts a slice of any ordered type.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q]
func SortAll[T cmp.Ordered](a []T) {
	slices.Sort(a)
}

// SortWords calls the generic SortAll on strings.
//
//lean:ensures len(words) == len(old(words)) && perm(words, old(words))
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(words) ==> words[p] <= words[q]
func SortWords(words []string) {
	SortAll(words)
}

// Max gives the larger value, with < of the type.
//
//lean:ensures result >= a && result >= b
//lean:ensures result == a || result == b
func Max[T cmp.Ordered](a, b T) T {
	if a < b {
		return b
	}
	return a
}

// MaxName is Max on strings.
//
//lean:ensures result >= a && result >= b
//lean:ensures result == a || result == b
func MaxName(a, b string) string {
	return Max(a, b)
}

// HasName is slices.Contains on strings.
//
//lean:ensures result == (exists i int :: 0 <= i && i < len(names) && names[i] == name)
func HasName(names []string, name string) bool {
	return slices.Contains(names, name)
}

// HasInt is slices.Contains on ints.
//
//lean:ensures result == (exists i int :: 0 <= i && i < len(a) && a[i] == v)
func HasInt(a []int, v int) bool {
	return slices.Contains(a, v)
}

// IndexOf is slices.Index.
//
//lean:ensures -1 <= result && result < len(a)
//lean:ensures result >= 0 ==> a[result] == v
//lean:ensures forall i int :: 0 <= i && i < result ==> a[i] != v
//lean:ensures result == -1 ==> (forall i int :: 0 <= i && i < len(a) ==> a[i] != v)
func IndexOf(a []int, v int) int {
	return slices.Index(a, v)
}

// Equal is slices.Equal.
//
//lean:ensures result == (len(a) == len(b) && (forall i int :: 0 <= i && i < len(a) ==> a[i] == b[i]))
func Equal(a, b []string) bool {
	return slices.Equal(a, b)
}

// CloneSet changes the first element of a copy of a. The copy has its own
// memory, so a does not change.
//
//lean:requires len(a) > 0
//lean:ensures len(result) == len(a) && result[0] == x
//lean:ensures forall i int :: 1 <= i && i < len(a) ==> result[i] == a[i]
func CloneSet(a []int, x int) []int {
	b := slices.Clone(a)
	b[0] = x
	return b
}

// Reverse is slices.Reverse.
//
//lean:ensures len(a) == len(old(a)) && perm(a, old(a))
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> a[i] == old(a)[len(a)-1-i]
func Reverse(a []int) {
	slices.Reverse(a)
}

// InsertAt is slices.Insert of one value. It is an append function: the
// caller must write v = InsertAt(v, …).
//
//lean:requires 0 <= i && i <= len(a) && len(a) < 1000000
//lean:ensures len(result) == len(a) + 1 && result[i] == v
//lean:ensures forall k int :: 0 <= k && k < i ==> result[k] == a[k]
//lean:ensures forall k int :: i < k && k <= len(a) ==> result[k] == a[k-1]
func InsertAt(a []int, i, v int) []int {
	return slices.Insert(a, i, v)
}

// InsertAll is slices.Insert of a slice.
//
//lean:requires 0 <= i && i <= len(a) && len(a) + len(vs) < 1000000
//lean:ensures len(result) == len(a) + len(vs)
//lean:ensures forall k int :: 0 <= k && k < len(vs) ==> result[i+k] == vs[k]
func InsertAll(a []int, i int, vs []int) []int {
	return slices.Insert(a, i, vs...)
}

// DeleteRange is slices.Delete.
//
//lean:requires 0 <= i && i <= j && j <= len(a)
//lean:ensures len(result) == len(a) - (j - i)
//lean:ensures forall k int :: 0 <= k && k < i ==> result[k] == a[k]
//lean:ensures forall k int :: i <= k && k < len(result) ==> result[k] == a[k+j-i]
func DeleteRange(a []int, i, j int) []int {
	return slices.Delete(a, i, j)
}

// Pad gives a copy of a with x at the start and y at the end. It uses
// slices.Insert and slices.Delete on a local variable.
//
//lean:requires len(a) < 1000000
//lean:ensures len(result) == len(a) + 2 && result[0] == x && result[len(a)+1] == y
//lean:ensures forall k int :: 0 <= k && k < len(a) ==> result[k+1] == a[k]
func Pad(a []int, x, y int) []int {
	b := slices.Clone(a)
	b = slices.Insert(b, 0, x, x)
	b = slices.Delete(b, 0, 1)
	b = slices.Insert(b, len(b), y)
	return b
}

// CloneMap is maps.Clone.
//
//lean:ensures (result == nil) == (m == nil) && len(result) == len(m)
//lean:ensures has(result, k) == has(m, k) && result[k] == m[k]
func CloneMap(m map[string]int, k string) map[string]int {
	return maps.Clone(m)
}

// Merge is maps.Copy: it puts the entries of src in dst.
//
//lean:requires dst != nil
//lean:requires len(dst) + len(src) < 1000000
//lean:ensures dst != nil && len(old(dst)) <= len(dst) && len(dst) <= len(old(dst)) + len(src)
//lean:ensures has(src, k) ==> dst[k] == src[k]
//lean:ensures !has(src, k) ==> (has(dst, k) == has(old(dst), k) && dst[k] == old(dst)[k])
func Merge(dst, src map[string]int, k string) {
	maps.Copy(dst, src)
}

// SameMap is maps.Equal.
//
//lean:ensures result ==> has(a, k) == has(b, k) && a[k] == b[k]
//lean:ensures has(a, k) != has(b, k) ==> !result
func SameMap(a, b map[string]int, k string) bool {
	return maps.Equal(a, b)
}

// SameKeys is maps.EqualFunc with a function that ignores the values.
//
//lean:ensures result ==> has(a, k) == has(b, k)
func SameKeys(a map[string]int, b map[string]bool, k string) bool {
	return maps.EqualFunc(a, b, func(x int, y bool) bool { return true })
}

// PruneNegative is maps.DeleteFunc: it deletes the negative values.
//
//lean:ensures has(m, k) == (has(old(m), k) && old(m)[k] >= 0)
//lean:ensures has(m, k) ==> m[k] == old(m)[k]
//lean:ensures len(m) <= len(old(m))
func PruneNegative(m map[string]int, k string) {
	maps.DeleteFunc(m, func(_ string, v int) bool { return v < 0 })
}

// CompareNames is cmp.Compare on strings.
//
//lean:ensures (result == -1) == (a < b) && (result == 0) == (a == b) && (result == 1) == (a > b)
func CompareNames(a, b string) int {
	return cmp.Compare(a, b)
}

// CompareInts is cmp.Compare on ints.
//
//lean:ensures (result == -1) == (a < b) && (result == 0) == (a == b) && (result == 1) == (a > b)
func CompareInts(a, b int) int {
	return cmp.Compare(a, b)
}

// NameOr is cmp.Or on strings: name, or def if name is "".
//
//lean:ensures name != "" ==> result == name
//lean:ensures name == "" ==> result == def
func NameOr(name, def string) string {
	return cmp.Or(name, def)
}

// PortOr is cmp.Or on ints, with a constant last.
//
//lean:ensures port != 0 ==> result == port
//lean:ensures port == 0 && def != 0 ==> result == def
//lean:ensures port == 0 && def == 0 ==> result == 80
func PortOr(port, def int) int {
	return cmp.Or(port, def, 80)
}

// Largest is slices.Max.
//
//lean:requires len(a) > 0
//lean:ensures exists i int :: 0 <= i && i < len(a) && a[i] == result
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> a[i] <= result
func Largest(a []int) int {
	return slices.Max(a)
}

// Smallest is slices.Min of strings.
//
//lean:requires len(a) > 0
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> result <= a[i]
func Smallest(a []string) string {
	return slices.Min(a)
}

// Sorted is slices.IsSorted and sort.IntsAreSorted.
//
//lean:ensures result0 == result1
//lean:ensures result0 == (forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q])
func Sorted(a []int) (bool, bool) {
	return slices.IsSorted(a), sort.IntsAreSorted(a)
}

// Find is slices.BinarySearch.
//
//lean:ensures 0 <= result0 && result0 <= len(a)
//lean:ensures result1 == (result0 < len(a) && a[result0] == v)
//lean:ensures (forall p, q int :: 0 <= p && p <= q && q < len(a) ==> a[p] <= a[q]) ==> (forall k int :: 0 <= k && k < result0 ==> a[k] < v)
func Find(a []int, v int) (int, bool) {
	return slices.BinarySearch(a, v)
}

// Positions is sort.SearchInts and sort.SearchStrings, and
// sort.StringsAreSorted.
//
//lean:ensures 0 <= result0 && result0 <= len(a)
//lean:ensures 0 <= result1 && result1 <= len(names)
func Positions(a []int, x int, names []string, name string) (int, int, bool) {
	return sort.SearchInts(a, x), sort.SearchStrings(names, name), sort.StringsAreSorted(names)
}

// CompareSlices is slices.Compare.
//
//lean:ensures -1 <= result && result <= 1
func CompareSlices(a, b []int) int {
	return slices.Compare(a, b)
}

// Dedup is slices.Compact.
//
//lean:ensures len(result) <= len(a)
//lean:ensures len(a) > 0 ==> len(result) > 0
func Dedup(a []int) []int {
	return slices.Compact(a)
}

// Join2 is slices.Concat of two slices.
//
//lean:requires len(a) + len(b) < 1000000
//lean:ensures len(result) == len(a) + len(b)
func Join2(a, b []int) []int {
	return slices.Concat(a, b)
}

// Tile is slices.Repeat with a small count.
//
//lean:requires len(a) < 1000000
//lean:ensures len(result) == len(a) * int(n)
//lean:ensures forall k int :: 0 <= k && k < len(result) ==> result[k] == a[k%len(a)]
func Tile(a []int, n uint8) []int {
	return slices.Repeat(a, int(n))
}

// ReplaceRange is slices.Replace: a[i:j] becomes 7, 8.
//
//lean:requires 0 <= i && i <= j && j <= len(a) && len(a) < 1000000
//lean:ensures len(result) == len(a) - (j - i) + 2
//lean:ensures forall k int :: 0 <= k && k < i ==> result[k] == a[k]
//lean:ensures result[i] == 7 && result[i+1] == 8
func ReplaceRange(a []int, i, j int) []int {
	v := slices.Clone(a)
	v = slices.Replace(v, i, j, 7, 8)
	return v
}

// Grow is slices.Grow: the elements do not change.
//
//lean:requires len(a) < 1000000
//lean:ensures len(result) == len(a)
//lean:ensures forall k int :: 0 <= k && k < len(a) ==> result[k] == a[k]
func Grow(a []int) []int {
	v := slices.Clone(a)
	v = slices.Grow(v, 10)
	return v
}

// ClipFirst is slices.Clip: the elements do not change.
//
//lean:requires len(a) > 0 && len(a) < 1000000 && a[0] > -1000000 && a[0] < 1000000
//lean:ensures result == a[0] + len(a)
func ClipFirst(a []int) int {
	c := slices.Clip(a)
	return c[0] + len(c)
}

// Less is cmp.Less.
//
//lean:ensures result == (x < y)
func Less(x, y int) bool {
	return cmp.Less(x, y)
}

// SortedKeys is slices.Sorted(maps.Keys(m)): each key of m once, in
// increasing order. (As many keys as m has, each a key of m and each
// different, so each key of m is there.)
//
//lean:ensures len(result) == len(m)
//lean:ensures forall i int :: 0 <= i && i < len(result) ==> has(m, result[i])
//lean:ensures forall i, j int :: 0 <= i && i < j && j < len(result) ==> result[i] < result[j]
func SortedKeys(m map[int]int) []int {
	return slices.Sorted(maps.Keys(m))
}

// KeyCount collects the keys in the order of range, which Go does not fix.
//
//lean:ensures result == len(m)
func KeyCount(m map[string]int) int {
	return len(slices.Collect(maps.Keys(m)))
}

// SortedValues is slices.Sorted(maps.Values(m)).
//
//lean:ensures len(result) == len(m)
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(result) ==> result[p] <= result[q]
func SortedValues(m map[string]int) []int {
	return slices.Sorted(maps.Values(m))
}

// ValueCount collects the values in the order of range.
//
//lean:ensures result == len(m)
func ValueCount(m map[int]string) int {
	return len(slices.Collect(maps.Values(m)))
}

// SortedCopy is slices.Sorted(slices.Values(a)): a sorted copy.
//
//lean:ensures len(result) == len(a) && perm(result, a)
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(result) ==> result[p] <= result[q]
func SortedCopy(a []int) []int {
	return slices.Sorted(slices.Values(a))
}

// CopyAll is slices.Collect(slices.Values(a)).
//
//lean:ensures len(result) == len(a)
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> result[i] == a[i]
func CopyAll(a []string) []string {
	return slices.Collect(slices.Values(a))
}

// KeysByValue sorts the keys by their values, and by key for equal values.
//
//lean:ensures len(result) == len(m)
//lean:ensures forall i int :: 0 <= i && i < len(result) ==> has(m, result[i])
func KeysByValue(m map[string]int) []string {
	return slices.SortedFunc(maps.Keys(m), func(a, b string) int {
		return cmp.Or(cmp.Compare(m[a], m[b]), cmp.Compare(a, b))
	})
}

// ValuesDesc is slices.SortedFunc of maps.Values, in decreasing order.
//
//lean:ensures len(result) == len(m)
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(result) ==> result[p] >= result[q]
func ValuesDesc(m map[int]int) []int {
	return slices.SortedFunc(maps.Values(m), func(x, y int) int { return cmp.Compare(y, x) })
}

// Descending is slices.SortedStableFunc of slices.Values.
//
//lean:ensures len(result) == len(a) && perm(result, a)
//lean:ensures forall p, q int :: 0 <= p && p <= q && q < len(result) ==> result[p] >= result[q]
func Descending(a []int) []int {
	return slices.SortedStableFunc(slices.Values(a), func(x, y int) int { return cmp.Compare(y, x) })
}
