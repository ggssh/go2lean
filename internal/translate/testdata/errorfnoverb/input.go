package errorfnoverb

import (
	"fmt"
	"io"
)

// A format that ends in the middle of a verb.
func F() error {
	return fmt.Errorf("%w%", io.EOF)
}
