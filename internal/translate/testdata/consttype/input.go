package consttype

// Each untyped constant has the type that Go infers for it, in every
// position: a constant before a shift (issue #331), after it, in a
// division, and in a shift of a constant.
func Byte(c byte) byte {
	return 9*(c>>6) + (c & 15)
}

func ByteReversed(c byte) byte {
	return (c>>6)*9 + (c & 15)
}

func Wide(x uint32, n uint) uint32 {
	return 3*(x>>4) - 1<<n + 7%(x|1)
}

func Signed(x int16) int16 {
	return -5*(x>>2) + 100/(x&7|1)
}
