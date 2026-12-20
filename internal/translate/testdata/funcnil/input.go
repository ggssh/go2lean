package funcnil

// A function value is an Option in the model, and nil is none (issue #241).

type Op func(int) int

type Hooks struct {
	Before func()
	Apply  Op
	Pair   func(int, int) int
}

func IsNil(f func(int) int) bool           { return f == nil }
func IsSet(f func(int) int) bool           { return f != nil }
func NilIs(f func(int) int) bool           { return nil == f }
func NamedNil(op Op) bool                  { return op == nil }
func FieldNil(h Hooks) bool                { return h.Apply == nil }
func PtrFieldSet(h *Hooks) bool            { return h.Before != nil }
func Zero() bool                           { var f func(); return f == nil }
func Made() bool                           { f := func() {}; return f != nil }
func Elem(fs []func(), i int) bool         { return fs[i] == nil }
func Entry(m map[string]Op, k string) bool { return m[k] == nil }

func double(x int) int { return 2 * x }

func Ref() bool {
	f := double
	return f != nil
}

func Default(f func(int) int, x int) int {
	if f == nil {
		f = double
	}
	return f(x)
}

func CallIfSet(h Hooks, x int) int {
	if h.Apply != nil {
		return h.Apply(x)
	}
	return x
}

func Before(h Hooks) int {
	n := 0
	if h.Before != nil {
		h.Before()
		n++
	}
	return n
}

func Call2(h Hooks) int {
	if h.Pair == nil {
		return -1
	}
	return h.Pair(1, 2)
}

// Calls a nil function: panics.
func CallNil() int {
	var f func(int) int
	return f(1)
}

func Reset(h Hooks) Hooks {
	h.Apply = nil
	return h
}

func Fill(h Hooks) Hooks {
	if h.Apply == nil {
		h.Apply = double
	}
	return h
}

func Set(fs []func(), i int) int {
	n := 0
	for j := range fs {
		if fs[j] != nil {
			n++
		}
	}
	return n + i
}
