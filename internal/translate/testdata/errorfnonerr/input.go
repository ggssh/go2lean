package errorfnonerr

import "fmt"

// An operand that is not an error.
func F() error {
	return fmt.Errorf("%w", 3)
}
