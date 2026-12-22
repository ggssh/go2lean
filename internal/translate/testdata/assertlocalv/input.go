package p

// A panicking type assertion in a function with a local named v: the pattern
// of the model must not shadow it (#775).

//lean:ensures true
func Add(x any) int {
	v := 1
	n := x.(int)
	v += n
	return v
}
