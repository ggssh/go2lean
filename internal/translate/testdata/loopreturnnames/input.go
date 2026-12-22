package p

// An early return in a loop of a negative literal (#739), and of a function
// that has a local named v, the name that the generator used for the pattern
// of the returned value (#736).

//lean:ensures result >= -1 && result <= 1
func Sign(xs []int) int {
	for _, x := range xs {
		if x < 0 {
			return -1
		}
	}
	return 0
}

//lean:ensures true
func Collect(in []int) ([]int, bool) {
	v := []int{}
	for _, x := range in {
		if x < 0 {
			return nil, false
		}
		v = append(v, x)
	}
	return v, true
}
