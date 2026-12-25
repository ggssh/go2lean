// Package partwrite writes memory that has two names through a part of a
// slice (issue #967).
package partwrite

func two() ([]int, []int) {
	s := make([]int, 3)
	return s, s
}

func rows() ([][]int, [][]int) {
	s := [][]int{{1}, {2}, {3}}
	return s, s
}

func Part() int {
	a, b := two()
	a[1:][0] = 5
	return b[1]
}

func Name() int {
	a, b := two()
	u := a[1:]
	u[0] = 5
	return b[1]
}

func Inner() int {
	a, b := rows()
	a[1:][0][0] = 5
	return b[1][0]
}

type box struct{ v []int }

func boxes() ([]box, []box) {
	s := []box{{[]int{1}}, {[]int{2}}}
	return s, s
}

func Field() int {
	a, b := boxes()
	a[1:][0].v[0] = 5
	return b[1].v[0]
}

func pointers() ([]*box, []*box) {
	s := []*box{{[]int{1}}, {[]int{2}}}
	return s, s
}

func Star() int {
	a, b := pointers()
	*a[1:][0] = box{[]int{7}}
	return b[1].v[0]
}

func inner() ([][]int, []int) {
	x := []int{1}
	return [][]int{{0}, x}, x
}

// Index: a[1:][0] is a[1].
func Index() int {
	a, x := inner()
	a[1:][0][0] = 5
	return x[0]
}

// Before reads the other name before the write: it has no error.
func Before() int {
	a, b := two()
	n := b[1]
	a[1:][0] = 5
	return n + a[1]
}
