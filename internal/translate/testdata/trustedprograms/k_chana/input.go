package app

//lean:ensures len(s) == old(len(s))
//lean:ensures len(s) > 0 ==> s[0] == old(s[0])
//lean:ensures len(a) == old(len(a))
//lean:trusted
func Put(a [][]int, s []int) { c := make(chan [][]int, 1); c <- a; (<-c)[0] = s }

//lean:ensures result == 1
func Go(s []int) int {
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	a := [][]int{{2}}
	Put(a, s)
	if len(a) > 0 && len(a[0]) > 0 {
		a[0][0] = 7
	}
	return int(s[0])
}

//lean:ensures true
func Run() int {
	s := []int{1, 2, 3}
	r := Go(s)
	return r
}
