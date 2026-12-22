package tupleifaceassign

// Issue #805: a value of a concrete type assigned to an interface variable
// in a tuple assignment is converted to the interface type.
type I interface{ Get() int }

type S struct{ n int }

func (s S) Get() int { return s.n }

//lean:ensures result == n + 1
func Define(n int) int {
	var i I
	i, z := S{n: n}, 1
	return i.Get() + z
}

//lean:ensures result == n + 1
func Assign(n int) int {
	var i I
	var z int
	i, z = S{n: n}, 1
	return i.Get() + z
}

func pair(n int) (S, int) { return S{n: n}, 1 }

//lean:ensures result == n + 1
func FromCall(n int) int {
	var i I
	var z int
	i, z = pair(n)
	return i.Get() + z
}

type E struct{}

func (E) Error() string { return "e" }

//lean:ensures result == true
func ToError() bool {
	var err error
	var ok bool
	err, ok = E{}, true
	return err != nil && ok
}
