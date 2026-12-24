// Package paramaddr has calls that get the address of a parameter and only
// read it or write a part of it, which the caller sees (issue #928).
package paramaddr

type Stack []int

func (s *Stack) Set(x int) { (*s)[0] = x }

func (s Stack) First() int { return s[0] }

// Both calls methods of both kinds.
func (s *Stack) Both() int {
	s.Set(2)
	return (*s).First() + s.First()
}

func set(s *[]int, x int) {
	if s == nil || len(*s) == 0 {
		return
	}
	(*s)[0] = x
}

func through(s *[]int) { set(s, 3) }

func put(m *map[int]int) { (*m)[1] = 2 }

func Method(s Stack) int { return s.Both() }
func Slice(s []int)      { set(&s, 1) }
func Through(s []int)    { through(&s) }
func Map(m map[int]int)  { put(&m) }

type T struct{ items []int }

func cut(s *[]int) { *s = nil }

// Field sets a field of the memory of the caller.
func Field(t *T) { cut(&t.items) }

//lean:decreases n
func fill(s *[]int, n int) {
	if n <= 0 || n > len(*s) {
		return
	}
	(*s)[n-1] = n
	fill(s, n-1)
}

func Recursive(s []int) { fill(&s, len(s)) }

type Tool struct{ n int }

func (t Tool) First(s *[]int) {
	for i := range *s {
		(*s)[i] = t.n
	}
}

func Argument(s []int) { Tool{1}.First(&s) }
