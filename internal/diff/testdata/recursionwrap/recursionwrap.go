// Package recursionwrap has functions that only call a recursive function
// whose measure does not get smaller (below 5). The compiled Lean can compute
// two equal calls once, and run-diff must still know that the result of each
// one is unknown (issue #797).
package recursionwrap

// At returns in Go.
//
//lean:decreases n
func At(n int) int {
	if n >= 5 {
		return 1
	}
	return At(n + 1)
}

func AtWrap(n int) int { return At(n) }

func AtTwin(n int) int { return At(n) }

// Panics panics in Go, as the model does where it stops.
//
//lean:decreases n
func Panics(n int) int {
	if n >= 5 {
		return []int{1}[n]
	}
	return Panics(n + 1)
}

func PanicsWrap(n int) int { return Panics(n) }

func PanicsTwin(n int) int { return Panics(n) }

type upErr struct{ n int }

//lean:decreases n
func up(n int) string {
	if n >= 5 {
		return "x"
	}
	return up(n + 1)
}

// Error stops in the model, which reads a default value for its text.
func (e upErr) Error() string { return up(e.n) }

func ErrWrap(n int) string { return up(n) }

func ErrText(n int) int {
	var err error = upErr{n}
	if err.Error() == "" {
		return 6
	}
	return 5
}

// Lean computes a function with no parameters once.
func OnceStop() int { return At(2) }

func OnceStopTwin(n int) int { return OnceStop() + n }

func OncePanic() int { return Panics(2) }

func OncePanicTwin() int { return OncePanic() }

type badErr struct{ n int }

//lean:decreases n
func text(n int) string {
	if n >= 5 {
		return []string{"x"}[n]
	}
	return text(n + 1)
}

func (e badErr) Error() string { return text(e.n) }

// OnceText panics in Go, and the model returns 1.
func OnceText() int {
	var err error = badErr{3}
	_ = err.Error()
	return 1
}
