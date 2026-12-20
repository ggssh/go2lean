package app

import (
	"bytes"

	"example.com/buffergrowpkg/lib"
)

// Check unreads here, and package lib grows (issue #482): translated (it was rejected before #557), and
// each Grow takes a fresh tick.
func Check() bool {
	var b bytes.Buffer
	b.WriteString("ab")
	b.ReadByte()
	err := b.UnreadByte()
	return err == nil && lib.Reserve() == 0
}
