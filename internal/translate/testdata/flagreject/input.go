package flagreject

import "flag"

type Config struct{ name string }

// Two registrations of one name panic in Go.
func First() int {
	n := flag.Int("n", 1, "a")
	flag.Parse()
	return *n
}

func Second() int {
	n := flag.Int("n", 2, "b")
	flag.Parse()
	return *n
}

func Dynamic(name string) int {
	n := flag.Int(name, 1, "a")
	flag.Parse()
	return *n
}

func Loop() int {
	t := 0
	//lean:decreases 2 - i
	for i := 0; i < 2; i++ {
		n := flag.Int("loop", 1, "a")
		flag.Parse()
		t += *n
	}
	return t
}

// Setup is called twice: the second call panics in Go.
func Setup() int {
	n := flag.Int("setup", 1, "a")
	flag.Parse()
	return *n
}

func Twice() int { return Setup() + Setup() }

// A read before flag.Parse is not the value after it.
func Before() bool {
	n := flag.Int("before", 1, "a")
	a := *n
	flag.Parse()
	return a == *n
}

// Registered after flag.Parse.
func After() int {
	flag.Parse()
	n := flag.Int("after", 1, "a")
	return *n
}

// A write that a later flag.Parse overwrites.
func Write() int {
	n := flag.Int("write", 1, "a")
	flag.Parse()
	*n = 5
	return *n
}

func Escape() *int {
	n := flag.Int("escape", 1, "a")
	flag.Parse()
	return n
}

func Discard() {
	flag.Int("discard", 1, "a")
}

func VarWrite() int {
	var x int
	flag.IntVar(&x, "varwrite", 1, "a")
	flag.Parse()
	x++
	return x
}

func Field(c *Config) {
	flag.StringVar(&c.name, "field", "", "a")
	flag.Parse()
}

// Issue #602: the same registration reached by other routes.

type Registrar interface{ Reg() }

type R struct{}

// Reg is called twice through the interface, which is not a use of R.Reg.
func (R) Reg() int {
	n := flag.Int("viaiface", 1, "a")
	flag.Parse()
	return *n
}

func ViaIface(r Registrar) { r.Reg(); r.Reg() }

type G[T any] struct{}

// The call of an instance of a generic method is not a use of this method.
func (G[T]) Reg() int {
	n := flag.Int("viagen", 1, "a")
	flag.Parse()
	return *n
}

func ViaGeneric() int { var g G[int]; return g.Reg() + g.Reg() }

func RegValue() int {
	n := flag.Int("viavalue", 1, "a")
	flag.Parse()
	return *n
}

func ViaValue() int { f := RegValue; return f() + f() }

func RegGo() int {
	n := flag.Int("viago", 1, "a")
	flag.Parse()
	return *n
}

func ViaGo() {
	go RegGo()
	go RegGo()
}

func init() {
	var x int
	flag.IntVar(&x, "initdup", 0, "")
}

func init() {
	var x int
	flag.IntVar(&x, "initdup", 0, "")
}
