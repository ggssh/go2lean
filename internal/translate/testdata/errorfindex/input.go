package errorfindex

import (
	"fmt"
	"io"
)

// An argument index.
func F() error {
	return fmt.Errorf("%[1]w", io.EOF)
}
