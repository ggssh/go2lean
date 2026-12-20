package ptrstructcmpreject

type N struct{ X int }

// S holds a pointer to a value that is not on the heap. The value model
// compares the pointed-to values, and Go compares the addresses.
type S struct{ P *N }

func Same(a, b S) bool {
	return a == b
}
