package app

// These types have no end for a walk that does not know where it was.
type T []T

type M map[string]M

type C struct {
	f, g *C
	s    []int
}

//lean:trusted
func F(t T, m M, s []int) { s[0] = 1 }

//lean:trusted
func G(m *M, t T, c *C) { t[0] = nil }

//lean:trusted
func Keep(s []int, c *C) { c.f.g.s = s }
