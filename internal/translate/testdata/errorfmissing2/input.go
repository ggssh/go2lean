package errorfmissing2

import (
	"fmt"
	"io"
)

// The second %w has no operand.
func F() error {
	return fmt.Errorf("%w %w", io.EOF)
}
