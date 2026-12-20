// Package funcnil compares function values with nil (go2lean issue #241). A
// function value of the model is an Option of a Lean function, and nil is
// none. The functions take integers only, so that run-diff can compare each
// one with Go.
package funcnil

func double(x int) int { return 2 * x }
func inc(x int) int    { return x + 1 }

// Hooks has two optional steps.
type Hooks struct {
	Pre  func(int) int
	Post func(int) int
}

// Pipeline runs the steps that are set: the zero value of a field is nil.
//
//lean:requires 0 <= x && x <= 1000
//lean:ensures usePre && usePost ==> result == 2*x + 1
//lean:ensures usePre && !usePost ==> result == 2*x
//lean:ensures !usePre && usePost ==> result == x + 1
//lean:ensures !usePre && !usePost ==> result == x
func Pipeline(x int, usePre, usePost bool) int {
	var h Hooks
	if usePre {
		h.Pre = double
	}
	if usePost {
		h.Post = inc
	}
	if h.Pre != nil {
		x = h.Pre(x)
	}
	if h.Post != nil {
		x = h.Post(x)
	}
	return x
}

// OrDefault uses inc if set and double otherwise.
//
//lean:requires 0 <= x && x <= 1000
//lean:ensures set ==> result == x + 1
//lean:ensures !set ==> result == 2*x
func OrDefault(set bool, x int) int {
	var f func(int) int
	if set {
		f = inc
	}
	if f == nil {
		f = double
	}
	return f(x)
}

// Lookup calls the function of a key. A key that the map does not have, and a
// key whose value is nil, give -1.
//
//lean:requires 0 <= x && x <= 1000
//lean:ensures k == 1 ==> result == 2*x
//lean:ensures k == 2 ==> result == x + 1
//lean:ensures k != 1 && k != 2 ==> result == -1
func Lookup(k, x int) int {
	ops := map[int]func(int) int{1: double, 2: inc, 3: nil}
	f := ops[k]
	if f == nil {
		return -1
	}
	return f(x)
}

// Count counts the functions that are set in a slice (2). run-diff compares
// the result with Go.
func Count() int {
	fs := []func(int) int{double, nil, inc, nil}
	n := 0
	for _, f := range fs {
		if f != nil {
			n++
		}
	}
	return n
}

// Reset sets a field to nil after it was set.
//
//lean:ensures result == -1
func Reset() int {
	h := Hooks{Pre: double}
	h.Pre = nil
	if h.Pre == nil {
		return -1
	}
	return h.Pre(1)
}

// Method compares a method value with nil.
type Adder struct{ K int }

func (a Adder) Add(x int) int { return x + a.K }

//lean:requires -1000 <= k && k <= 1000 && -1000 <= x && x <= 1000
//lean:ensures result == x + k
func Method(k, x int) int {
	f := Adder{K: k}.Add
	if f != nil {
		return f(x)
	}
	return 0
}

// CallNil calls a nil function: Go panics, and so does the model.
//
//lean:ensures false
//lean:may_panic
func CallNil(x int) int {
	var f func(int) int
	if f != nil {
		return 0
	}
	return f(x)
}
