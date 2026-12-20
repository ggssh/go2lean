package heapzeroreject

// Empty has no fields. Go may give two allocations of it the same address,
// so a comparison of two pointers is unspecified (issue #450).
//
//lean:heap
type Empty struct{}

// Unit is a named struct of size zero.
type Unit struct{}

// Nested has only fields of size zero.
//
//lean:heap
type Nested struct {
	U Unit
	A [3]Unit
}

// Arr is an array of length zero in a struct.
//
//lean:heap
type Arr struct {
	A [0]int
}

var a, b *Empty

//lean:ensures result
func Fresh() bool {
	a = &Empty{}
	b = &Empty{}
	return a != b
}
