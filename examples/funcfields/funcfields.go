// Package funcfields has structs with fields of a function type, for go2lean
// issue #91: a field set in a literal and by an assignment, a call of the
// field, a function literal and a method value in a field, and a struct with
// a function passed by value. A call of a nil field panics, as in Go (the
// golden test funcfield of the translator has it).
//
// The numbers are bounded, so that no addition overflows.
package funcfields

// Op is a named operation on integers.
type Op struct {
	Name  string
	Apply func(int) int
}

// Twice applies o two times. The caller must give an o whose function does
// not panic.
//
//lean:requires forall y int :: returns(o.Apply(y))
//lean:ensures result == o.Apply(o.Apply(x))
func Twice(o Op, x int) int {
	return o.Apply(o.Apply(x))
}

// Then applies a and then b.
//
//lean:requires forall y int :: returns(a.Apply(y)) && returns(b.Apply(y))
//lean:ensures result == b.Apply(a.Apply(x))
func Then(a, b Op, x int) int {
	return b.Apply(a.Apply(x))
}

// Adder gives an Op that adds k: a function literal in a field. It holds
// the value of k.
//
//lean:requires -1000 <= k && k <= 1000
//lean:ensures forall y int :: -1000 <= y && y <= 1000 ==> returns(result.Apply(y)) && result.Apply(y) == y + k
func Adder(k int) Op {
	return Op{Name: "add", Apply: func(x int) int { return x + k }}
}

// AddTwice adds k to x two times, through Adder and Twice.
//
//lean:requires -1000 <= k && k <= 1000 && -1000 <= x && x <= 1000
//lean:ensures result == x + 2 * k
func AddTwice(k, x int) int {
	o := Adder(k)
	return o.Apply(o.Apply(x))
}

// Range is an interval of integers.
type Range struct {
	Lo, Hi int
}

// Clamp gives the integer of r nearest to x.
//
// It says what it gives for each r, also for Lo > Hi: Lo below the interval,
// else Hi above it, else x.
//
//lean:ensures r.Lo <= r.Hi ==> r.Lo <= result && result <= r.Hi
//lean:ensures x < r.Lo ==> result == r.Lo
//lean:ensures x >= r.Lo && x > r.Hi ==> result == r.Hi
//lean:ensures r.Lo <= x && x <= r.Hi ==> result == x
func (r Range) Clamp(x int) int {
	if x < r.Lo {
		return r.Lo
	}
	if x > r.Hi {
		return r.Hi
	}
	return x
}

// ClampOp clamps x with a method value in a field: the Op holds a copy of r.
//
//lean:requires r.Lo <= r.Hi
//lean:ensures r.Lo <= result && result <= r.Hi
func ClampOp(r Range, x int) int {
	var o Op
	o.Name = "clamp"
	o.Apply = r.Clamp
	return o.Apply(x)
}

// Machine runs a step function on its state.
type Machine struct {
	State int
	Step  func(int) int
}

// WithStep gives m with the step f: an assignment to the field of a copy.
//
//lean:requires forall y int :: returns(f(y))
//lean:ensures result.State == m.State
//lean:ensures forall y int :: returns(result.Step(y)) && result.Step(y) == f(y)
func WithStep(m Machine, f func(int) int) Machine {
	m.Step = f
	return m
}

// Run runs the step of m n times from its state. A contract cannot say the
// n-fold composition of a function for each n, so it says the results for
// n <= 0, 1 and 2.
//
//lean:requires forall y int :: returns(m.Step(y))
//lean:ensures n <= 0 ==> result == m.State
//lean:ensures n == 1 ==> result == m.Step(m.State)
//lean:ensures n == 2 ==> result == m.Step(m.Step(m.State))
func Run(m Machine, n int) int {
	s := m.State
	//lean:invariant 0 <= i && (n <= 0 ==> i == 0) && (n > 0 ==> i <= n)
	//lean:invariant i == 0 ==> s == m.State
	//lean:invariant i == 1 ==> s == m.Step(m.State)
	//lean:invariant i == 2 ==> s == m.Step(m.Step(m.State))
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		s = m.Step(s)
	}
	return s
}

// CountTo runs a machine that adds k, n times from 0, for an n of at most
// 100.
//
//lean:requires -1000 <= k && k <= 1000
//lean:ensures n <= 0 ==> result == 0
//lean:ensures n == 1 ==> result == k
//lean:ensures n == 2 ==> result == 2 * k
//lean:weak the contract of Run says the results for n <= 2 only, so it cannot say that n is clamped to 100
func CountTo(k, n int) int {
	n = Range{Lo: 0, Hi: 100}.Clamp(n)
	m := WithStep(Machine{}, func(x int) int { return x + k })
	return Run(m, n)
}

// Copied passes a struct with a function by value and changes the copy: the
// function of the copy is the same function.
//
//lean:requires -1000 <= k && k <= 1000 && -1000 <= x && x <= 1000
//lean:ensures result == 2 * (x + k)
func Copied(k, x int) int {
	o := Adder(k)
	c := o
	c.Name = "copy"
	return o.Apply(x) + c.Apply(x)
}

// Pipeline keeps its steps in a slice of function values (issue #45).
//
//lean:requires -1000 <= x && x <= 1000
//lean:ensures result == 2 * (x + 1)
func Pipeline(x int) int {
	steps := []func(int) int{
		func(v int) int { return v + 1 },
		func(v int) int { return 2 * v },
	}
	return steps[1](steps[0](x))
}

// ApplyNamed looks the operation up in a map of function values.
//
//lean:requires -1000 <= x && x <= 1000
//lean:ensures name == "double" ==> result == 2 * x
//lean:ensures name == "inc" ==> result == x + 1
//lean:ensures name != "double" && name != "inc" ==> result == x
func ApplyNamed(name string, x int) int {
	ops := map[string]func(int) int{
		"double": func(v int) int { return 2 * v },
		"inc":    func(v int) int { return v + 1 },
	}
	if f, ok := ops[name]; ok {
		return f(x)
	}
	return x
}

// CallNil calls the zero value of a function in a slice: Go panics, and so
// does the model.
//
//lean:ensures false
//lean:may_panic
func CallNil(x int) int {
	fs := make([]func(int) int, 1)
	return fs[0](x)
}
