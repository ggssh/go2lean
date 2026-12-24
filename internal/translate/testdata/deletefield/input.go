// Package deletefield has functions whose only write is delete(s.m, k): the
// caller gets the parameter back.
package deletefield

type set struct{ m map[string]int }

func (s *set) del(k string) { delete(s.m, k) }

func (s *set) both(a, b string) {
	s.del(a)
	delete((*s).m, b)
}

func Method() int {
	s := &set{map[string]int{"a": 1, "b": 2}}
	s.del("a")
	return len(s.m)
}

func Through() int {
	s := set{map[string]int{"a": 1, "b": 2}}
	s.both("a", "b")
	return len(s.m)
}

type outer struct{ s *set }

func (o *outer) del(k string) { delete(o.s.m, k) }

func Nested() int {
	o := &outer{&set{map[string]int{"a": 1}}}
	o.del("a")
	return len(o.s.m)
}

func delPointer(m *map[string]int) { delete(*m, "a") }

func Pointer() int {
	m := map[string]int{"a": 1}
	delPointer(&m)
	return len(m)
}

func delFirst(s []map[string]int) {
	if len(s) > 0 {
		delete(s[0], "a")
	}
}

func Element() int {
	s := []map[string]int{{"a": 1}}
	delFirst(s)
	return len(s[0])
}
