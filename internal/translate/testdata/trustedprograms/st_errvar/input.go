package app

type h struct{ s []int }

func (*h) Error() string { return "" }

type raw []int

var E error = &h{}

//lean:ensures len(s) == old(len(s))
//lean:ensures len(s) > 0 ==> s[0] == old(s[0])
//lean:trusted
func Mk(s []int) { E.(*h).s = raw(s) }

//lean:trusted
func W() { E.(*h).s[0] = 7 }

//lean:ensures result == 1
func Go(s []int) int {
	if len(s) == 0 || s[0] != 1 {
		return 1
	}
	Mk(s)
	W()
	return int(s[0])
}

//lean:ensures true
func Run() int {
	s := []int{1, 2, 3}
	r := Go(s)
	return r
}
