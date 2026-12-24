// Package deferwrite has deferred calls that read memory that nothing writes
// after the defer statement (issue #971).
package deferwrite

func see(s []int) {
	if len(s) > 0 && s[0] == 9 {
		panic("nine")
	}
}

func must(x int, name string) {
	if x == 9 {
		panic(name)
	}
}

type T struct{ n int }

func (t T) Check() { must(t.n, "t") }

// The write is before the defer.
func Before(s []int) int {
	s[0] = 3
	defer see(s)
	return s[0]
}

// The variable gets another slice: the call has the old one, as in Go.
func Rebind(s []int) int {
	defer see(s)
	s = nil
	x := 1
	x++
	return x + len(s)
}

// The arguments hold no memory.
func Numbers(s []int) int {
	t := T{s[0]}
	defer t.Check()
	defer must(s[0], "s")
	s[0] = 9
	t.n = 9
	return 1
}

func all(xs ...int) { must(len(xs), "all") }

// The slice of the arguments is new.
func Variadic(s []int) int {
	defer all(len(s), 2)
	s[0] = 1
	return len(s)
}

// Rest passes a slice as the ... parameter.
func Rest(xs []int) int {
	defer all(xs...)
	defer all()
	return len(xs)
}

func two(s []int, e any, u uint8) { must(len(s), "two") }

// Nil has arguments that take the type of the parameter.
func Nil(a int) int {
	defer two(nil, a, 200)
	defer two(nil, nil, 1)
	return a
}

func gen[T any](x T, xs ...T) { must(len(xs), "gen") }

// Generic packs the arguments of an instance.
func Generic(a int) int {
	defer gen(a, a, 3)
	defer gen("a")
	return a
}
