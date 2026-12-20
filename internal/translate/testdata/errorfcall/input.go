package errorfcall

import "fmt"

var n int

func next() error {
	n++
	return nil
}

// The operand of %w is evaluated once in Go.
func Once() error {
	return fmt.Errorf("%w", next())
}
