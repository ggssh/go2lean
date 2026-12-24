package app

// The parameter can have an error in it, which another package made.
type B struct {
	X any
	N int
}

//lean:trusted
func F(b *B) error { b.N = 1; return nil }
