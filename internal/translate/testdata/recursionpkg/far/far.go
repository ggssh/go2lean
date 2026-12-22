package far

// Err has an Error method that does not end if N is odd.
type Err struct{ N int }

//lean:decreases n
func text(n int) string {
	if n == 0 {
		return "x"
	}
	return text(n - 2)
}

func (e Err) Error() string { return text(e.N) }

// New gives an error whose text does not end.
func New() error { return Err{3} }
