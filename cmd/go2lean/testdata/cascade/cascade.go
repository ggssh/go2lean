package cascade

// Count reads a number from a map of any values. The type assertion is
// unsupported, so ok and v have no value, and each use of them is a cascade
// of that one error.
func Count(m map[string]any) int {
	v, ok := m["n"].(float64)
	if !ok {
		return 0
	}
	if ok && v > 1 {
		return int(v)
	}
	return 1
}

// Plain translates.
func Plain(a, b int) int {
	return a + b
}

// Trusted is trusted.
//
//lean:trusted
//lean:ensures true
func Trusted(a int) int {
	return a
}
