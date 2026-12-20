package app

import (
	"bytes"

	"example.com/bufcappkg/lib"
)

// Check unreads here, and package lib grows (issue #482): rejected, for
// the program is not proved to keep the buffers apart.
func Check() bool {
	var b bytes.Buffer
	b.WriteString("ab")
	b.ReadByte()
	err := b.UnreadByte()
	return err == nil && lib.Reserve() == 0
}
