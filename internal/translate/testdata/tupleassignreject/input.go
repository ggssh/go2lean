package tupleassignreject

// The slice a is a target and the slice of a target: Go indexes the old a.
func Reuse() int {
	a := []int{1, 2}
	a, a[0] = []int{3}, 9
	return a[0]
}
