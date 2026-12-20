package errorfstar

import (
	"fmt"
	"io"
)

// A * width takes an operand.
func F() error {
	return fmt.Errorf("%*w", 5, io.EOF)
}
