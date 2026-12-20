package errorfpercent

import (
	"fmt"
	"io"
)

// The verb is %%: "%%w" has no verb w, and the operand is extra.
func F() error {
	return fmt.Errorf("%%w", io.EOF)
}
