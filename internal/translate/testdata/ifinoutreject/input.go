package ifinoutreject

func add(a []int, delta int) bool {
	a[0] += delta
	return a[0] > 0
}

func overlaps(a, b []int) bool {
	a[0] = 1
	return b[0] == 1
}

func Alias() bool {
	a := []int{0}
	if overlaps(a, a) {
		return true
	}
	return false
}

func ShortCircuit(run bool) int {
	a := []int{0}
	if run && add(a, 1) {
		return a[0]
	}
	return 0
}

func zero() int { return 0 }

func BadBorrow() int {
	a := []int{0}
	if add(a[zero():], 1) {
		return a[0]
	}
	return 0
}
