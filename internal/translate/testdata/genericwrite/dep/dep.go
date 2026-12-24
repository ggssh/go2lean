// Package dep has a generic type whose methods write, for another package.
package dep

type Stack[T any] struct{ Items []T }

func (s *Stack[T]) Push(x T) { s.Items = append(s.Items, x) }

func (s *Stack[T]) Fill(x T, n int) {
	if n <= 0 {
		return
	}
	s.Items = append(s.Items, x)
	s.Fill(x, n-1)
}

type Pair[K comparable, V any] struct {
	K K
	V V
	N int
}

func (p *Pair[K, V]) Set(k K, v V) { p.K, p.V, p.N = k, v, p.N+1 }

func (p Pair[K, V]) Into(xs []V) { xs[0] = p.V }
