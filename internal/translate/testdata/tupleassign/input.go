package tupleassign

type S struct{ A, B int }

// i, a[i] = 1, 2 indexes with the i from before the assignment (#335).
func IndexAfter() int {
	a := []int{0, 0, 0}
	i := 0
	i, a[i] = 1, 2
	return i*1000 + a[0]*100 + a[1]*10 + a[2]
}

func IndexBefore() int {
	a := []int{0, 0, 0}
	i := 0
	a[i], i = 2, 1
	return i*1000 + a[0]*100 + a[1]*10 + a[2]
}

func MapKey() int {
	m := map[int]int{0: 0, 1: 0}
	i := 0
	i, m[i] = 1, 7
	return i*100 + m[0]*10 + m[1]
}

func MapKeyFromTarget() int {
	m := map[int]int{0: 1, 1: 2}
	m[0], m[m[0]] = 7, m[0]+m[1]
	return m[0]*100 + m[1]
}

func Pair(s []int) (int, int) {
	s[0] = 9
	return 1, 2
}

func FromCall() int {
	s := []int{0, 0}
	i := 0
	i, s[i] = Pair(s)
	return i*100 + s[0]*10 + s[1]
}

// A map swap has no GoMap.swap (#343).
func MapSwap() int {
	m := map[int]int{0: 1, 1: 2}
	m[0], m[1] = m[1], m[0]
	return m[0]*10 + m[1]
}

func SliceSwap(a []int, i, j int) {
	a[i], a[j] = a[j], a[i]
}

func FieldSwap(s S) S {
	s.A, s.B = s.B, s.A
	return s
}

func ElemField(a []S, i int) {
	i, a[i].A = 1, 5
}

func Ptr(p, q *int) {
	*p, *q = *q, *p
}
