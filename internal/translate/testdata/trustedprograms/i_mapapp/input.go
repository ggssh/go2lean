package app

//lean:trusted
func Get(m map[int]int) int {
	var r []int
	for k := range m {
		r = append(r, k)
	}
	return r[0]
}

//lean:ensures true
func Run0() bool { a := Get(map[int]int{1: 1}); return a == Get(map[int]int{1: 1}) }
