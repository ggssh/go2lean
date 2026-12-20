package errorfdots

import (
	"errors"
	"io"
)

import "fmt"

// In Go, "%..w" is the verb '.' with the precision of the first '.', and
// then the text "w": it does not wrap io.EOF.
func Dots() bool {
	return errors.Is(fmt.Errorf("%..w", io.EOF), io.EOF)
}
