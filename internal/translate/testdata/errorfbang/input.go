package errorfbang

import (
	"fmt"
	"io"
)

// The verb is !.
func F() error {
	return fmt.Errorf("%!w", io.EOF)
}
