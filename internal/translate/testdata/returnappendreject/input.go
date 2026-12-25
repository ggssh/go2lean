// Package returnappendreject has uses of return append((*p)[i:], v) (claim
// #987) where a write is seen through two names, and forms of it that
// go2lean does not translate.
package returnappendreject

type P struct {
	a []int
	n int
}

func rest(s *[]int, v int) []int {
	*s = append(*s, v)
	return append((*s)[1:], v+1)
}

func push(s *[]int, v int) { *s = append(*s, v) }

func spare() []int {
	s := make([]int, 0, 10)
	s = append(s, 1, 2)
	return s
}

// Append: the append writes the last element of r.
func Append() int {
	s := spare()
	r := rest(&s, 3)
	s = append(s, 7)
	return r[len(r)-1]
}

func Push() int {
	s := spare()
	r := rest(&s, 3)
	push(&s, 7)
	return r[len(r)-1]
}

func Write() int {
	s := spare()
	r := rest(&s, 3)
	s[1] = 7
	return r[0]
}

func WriteResult() int {
	s := spare()
	r := rest(&s, 3)
	r[0] = 7
	return s[1]
}

func Two() int {
	s := spare()
	r := rest(&s, 3)
	q := rest(&s, 4)
	return r[len(r)-1] + q[0]
}

func Field() int {
	p := &P{a: spare()}
	r := rest(&p.a, 3)
	p.a = append(p.a, 7)
	return r[len(r)-1]
}

func longer() ([]int, []int) {
	s := spare()
	return s, s[:1]
}

func Longer() int {
	x, y := longer()
	r := rest(&y, 3)
	return x[1]*10 + len(r)
}

func keep(s *[]int) []int {
	r := rest(s, 3)
	push(s, 7)
	return r
}

// Forms that are errors.

func Value(s []int, v int) []int { return append(s[1:], v) }

func End(s *[]int, v int) []int {
	push(s, v)
	return append((*s)[:1], v)
}

func Deferred(s *[]int, v int) []int {
	defer func() { v = 0 }()
	*s = append(*s, v)
	return append((*s)[1:], v)
}

func pushed(s *[]int, v int) int {
	*s = append(*s, v)
	return v
}

func Call(s *[]int, v int) []int {
	push(s, v)
	return append((*s)[1:], pushed(s, 1))
}

func TwoResults(s *[]int, v int) ([]int, []int) {
	push(s, v)
	return append((*s)[1:], 1), append((*s)[1:], 2)
}

func Pointers(s *[]*P, v *P) []*P {
	*s = append(*s, v)
	return append((*s)[1:], v)
}

func Spread(s *[]int, v []int) []int {
	push(s, 1)
	return append((*s)[1:], v...)
}

func ReadOnly(s *[]int, v int) []int { return append((*s)[1:], v) }

func Stored(s *[]int, v int) int {
	push(s, v)
	r := append((*s)[1:], v)
	return len(r)
}

// The result holds the place itself, or memory behind the elements.

type holder struct{ p *[]int }

func hold(s *[]int) holder {
	push(s, 1)
	return holder{s}
}

func Hold() int {
	s := spare()
	h := hold(&s)
	s = append(s, 5)
	return len(*h.p)
}

func part(s *[]*P) []*P {
	*s = append(*s, &P{})
	return (*s)[1:]
}

func Part() int {
	s := []*P{{n: 1}}
	r := part(&s)
	return r[0].n + s[0].n
}

// inLiteral: the literal can run two times, and before an append of g.
func inLiteral(s *[]int) []int {
	f := func() []int { return append((*s)[1:], 7) }
	r := f()
	*s = append(*s, 1)
	return r
}

func Literal() int {
	s := spare()
	r := inLiteral(&s)
	return r[1]
}

// inLoop goes on after the append, and the loop reads what it wrote.
func inLoop(s *[]int) int {
	*s = append(*s, 3)
	n := 0
	//lean:invariant true
	for i, v := range *s {
		if i == 0 {
			t := append((*s)[:1], 9)
			n += len(t)
		}
		n += v
	}
	return n
}

func Loop() int {
	s := spare()
	return inLoop(&s)
}
