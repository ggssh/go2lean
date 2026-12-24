// Package emptystruct has values of the type struct{} (issue #928).
package emptystruct

type noop struct{}

type Set map[string]struct{}

type W struct {
	seen map[int]struct{}
	mark struct{}
}

var pill = struct{}{}

func (s Set) Add(k string) { s[k] = struct{}{} }

func (s Set) Has(k string) bool {
	_, ok := s[k]
	return ok
}

func Uniq(xs []int) []int {
	m := make(map[int]struct{}, len(xs))
	var out []int
	for _, x := range xs {
		if _, ok := m[x]; ok {
			continue
		}
		m[x] = pill
		out = append(out, x)
	}
	return out
}

func Two(a, b string) bool {
	s := Set{}
	s.Add(a)
	return s.Has(b)
}

func Lit(a int) int {
	w := W{seen: map[int]struct{}{a: {}, 2: {}}}
	w.mark = struct{}{}
	w.seen[1] = w.mark
	return len(w.seen)
}

func Slice(n int) int {
	x := []struct{}{{}, {}}
	x = append(x, struct{}{})
	return len(x) + n
}

func Key(a int) int {
	m := map[struct{}]int{}
	m[pill] = a
	m[struct{}{}]++
	return m[pill]
}

func Zero() (r struct{}) {
	var x struct{}
	if x != r {
		return struct{}{}
	}
	return
}

// Named converts between struct{} and a named type with no fields.
func Named(n noop) bool {
	var m noop = struct{}{}
	s := struct{}(n)
	s = m
	return noop(s) == n && s == n && n == struct{}{}
}

func Pass(x struct{}) (struct{}, int) { return x, 1 }

func Pointer() bool {
	p := &struct{}{}
	var q *struct{}
	return p != nil && q == nil
}
