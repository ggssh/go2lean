package sortreject

import "sort"

type Person struct {
	Name string
	Age  int
}

type byAge []Person

func (a byAge) Len() int           { return len(a) }
func (a byAge) Swap(i, j int)      { a[i], a[j] = a[j], a[i] }
func (a byAge) Less(i, j int) bool { return a[i].Age < a[j].Age }

// Swap does more than a swap, so the sort is not a sort of the elements.
type noisy []Person

func (a noisy) Len() int { return len(a) }
func (a noisy) Swap(i, j int) {
	a[i], a[j] = a[j], a[i]
	a[i].Age++
}
func (a noisy) Less(i, j int) bool { return a[i].Age < a[j].Age }

// Less reads another slice at the indexes.
type byOther []Person

var other = []int{3, 1, 2}

func (a byOther) Len() int           { return len(a) }
func (a byOther) Swap(i, j int)      { a[i], a[j] = a[j], a[i] }
func (a byOther) Less(i, j int) bool { return other[i] < other[j] }

// A call of a method of the type.
func Count(p []Person) int {
	return byAge(p).Len()
}

// The type in a declaration.
func Var(p []Person) {
	var b byAge = p
	sort.Sort(b)
}

// sort.Float64Slice: its Less puts NaN first, and floats have no order in
// the model.
func Rev(f []float64) {
	sort.Sort(sort.Reverse(sort.Float64Slice(f)))
}

// A type that does not have the standard form.
func Noisy(p []Person) {
	sort.Sort(noisy(p))
}

// A Less that is not a function of the two elements.
func Other(p []Person) {
	sort.Sort(byOther(p))
}

// A slice that is not a variable.
type holder struct{ p []Person }

func Field(h holder) {
	sort.Sort(byAge(h.p))
}
