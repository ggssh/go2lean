package lib

import "bytes"

// Reserve grows a buffer of its own.
func Reserve() int {
	var b bytes.Buffer
	b.Grow(1024)
	return b.Len()
}
