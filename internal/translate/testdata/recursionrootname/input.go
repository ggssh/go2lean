package recursionrootname

type T struct{ k int }

// Eval and T.Eval call each other: in the model of T.Eval, the short name
// Eval is T.Eval.
//
//lean:decreases 2 * n
func Eval(n int) int {
	if n <= 0 {
		return 7
	}
	return T{3}.Eval(n - 1)
}

//lean:decreases 2*n + 1
func (t T) Eval(n int) int { return Eval(n) }

type U struct{ Go int }

// Go has the name of a field of U.
//
//lean:decreases 2*n + 1
func Go(n int) int { return U{}.Run(n) }

//lean:decreases 2 * n
func (u U) Run(n int) int {
	if n <= 0 {
		return u.Go
	}
	return Go(n - 1)
}
