package recursionerror

type T struct{ N int }

//lean:decreases n
func bad(n int) string {
	if n == 0 {
		return "a"
	}
	return bad(n - 2)
}

func (t T) Error() string { return bad(t.N) }

// H never returns: the Error method of T has no end for 3.
//
//lean:may_panic
//lean:ensures result == 1
func H() int {
	var err error = T{3}
	_ = err.Error()
	return 1
}

func text(err error) string { return err.Error() }

//lean:may_panic
//lean:ensures result == 1
func Indirect() int {
	text(T{3})
	return 1
}
