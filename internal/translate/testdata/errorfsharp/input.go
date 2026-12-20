package errorfsharp

import (
	"fmt"
	"io"
)

// Go wraps, but prints the dynamic type of the error with %#w.
func F() error {
	return fmt.Errorf("%#w", io.EOF)
}
