package mapkeys

// SumKeys has a loop, so run-diff keeps its inputs small. A uint64 map key
// used to divide by zero in the generator (Goose's maps.go, issue #302).
func SumKeys(m map[uint64]uint64) uint64 {
	var s uint64
	for k := range m {
		s += k
	}
	return s
}
