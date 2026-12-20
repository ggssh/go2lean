package zerovaluesreject

// A type argument that is a fixed array: the generic code gets the zero value
// of the type argument from its Inhabited instance, whose default is a Lean
// slice with no element (issue #388).

type Box[T any] struct {
	V T
}

func Zero[T any]() T {
	var z T
	return z
}

func Make[T any](n int) []T {
	return make([]T, n)
}

func Calls() int {
	a := Zero[[2]byte]()
	b := Make[[2]byte](2)
	var x Box[[2]byte]
	return len(a) + len(b) + len(x.V)
}
