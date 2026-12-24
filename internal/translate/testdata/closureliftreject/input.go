package closureliftreject

import "slices"

// The literal is a value: another function calls it.
func Passed(a []int) int {
	n := 0
	f := func(x int) bool { n++; return x > 0 }
	slices.ContainsFunc(a, f)
	return n
}

// The code sets the variable of the literal again.
func SetTwice(a int) int {
	n := 0
	f := func() { n++ }
	if a > 0 {
		f = func() { n += 2 }
	}
	f()
	return n
}

// A test for nil uses the literal as a value.
func Compared(a int) int {
	n := 0
	f := func() { n++ }
	if f != nil {
		f()
	}
	return n
}

// The deferred call reads the variables when the function returns.
func Deferred(a int) int {
	n := a
	f := func() { n++ }
	defer f()
	n *= 2
	return n
}

// Another n hides the captured one at the call.
func Hidden(a int) int {
	n := a
	f := func() { n++ }
	for n := 0; n < 3; n++ {
		f()
	}
	return n
}

// The literal declares a variable with the name of the captured one.
func Again(a int) int {
	n := a
	f := func() int { m := n; n := m + 1; return n }
	n++
	return f()
}

// A goto can pass over the statement that sets the variable.
func Goto(a int) int {
	n := 0
	var f func()
	if a > 0 {
		goto done
	}
	f = func() { n++ }
	f()
done:
	return n
}

// A type of the function has no name outside it.
func LocalType(a int) int {
	type K struct{ v int }
	k := K{a}
	f := func() { k.v++ }
	f()
	return k.v
}

// A pointer to the captured variable is a second name for it.
func SecondName(a int) int {
	n := a
	p := &n
	f := func() int { *p = 5; return n }
	return f()
}

// The call is before the statement that sets the variable: it panics.
func Early(a int) int {
	n := 0
	var f func()
	for i := 0; i < a; i++ {
		if i > 0 {
			f()
		}
		if i == 0 {
			f = func() { n++ }
		}
	}
	return n
}
