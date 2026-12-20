package errorfmissing

import "fmt"

// A %w verb with no operand prints "%!w(MISSING)" and wraps nothing.
func Missing() error {
	return fmt.Errorf("%w")
}
