package errorfextra

import (
	"fmt"
	"io"
)

// An extra operand prints %!(EXTRA ...) with its dynamic type.
func F() error {
	return fmt.Errorf("%w", io.EOF, 1)
}
