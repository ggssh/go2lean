// Package recursion has recursive functions whose models run-diff compares
// with Go (issue #797).
package recursion

import "fmt"

// Fib calls itself twice in one expression.
//
//lean:decreases n
func Fib(n int) int {
	if n < 2 {
		return n
	}
	return Fib(n-1) + Fib(n-2)
}

// Upward recurses to a bound: the measure is the distance to it.
//
//lean:decreases 10 - n
func Upward(n int) int {
	if n >= 10 {
		return n
	}
	return Upward(n+1) * 2
}

// Nested is a call of itself in the argument of itself: Go runs the inner
// call first.
//
//lean:decreases n
func Nested(n int) int {
	if n <= 0 {
		return 0
	}
	return n - Nested(Nested(n-1))
}

// Female and Male are Hofstadter's sequences: each calls the other in the
// argument of its own call, with the same n for Male(1): two measures.
//
//lean:decreases 2*n + 1
func Female(n uint8) uint8 {
	if n == 0 {
		return 1
	}
	return n - Male(Female(n-1))
}

//lean:decreases 2 * n
func Male(n uint8) uint8 {
	if n == 0 {
		return 0
	}
	return n - Female(Male(n-1))
}

// quickSort writes its slice, and passes the bounds of a part.
//
//lean:decreases hi - lo
func quickSort(a []int, lo, hi int) {
	if hi-lo < 2 {
		return
	}
	p, k := a[lo], lo
	//lean:decreases hi - i
	for i := lo + 1; i < hi; i++ {
		if a[i] < p {
			k++
			a[i], a[k] = a[k], a[i]
		}
	}
	a[lo], a[k] = a[k], a[lo]
	quickSort(a, lo, k)
	quickSort(a, k+1, hi)
}

// Sort calls a recursive function that is not in its cycle.
func Sort(a []int) { quickSort(a, 0, len(a)) }

// Digits has two results, and changes its parameter before the call.
//
//lean:decreases n
func Digits(n uint) (count int, text string) {
	d := string(rune('0' + n%10))
	n /= 10
	if n == 0 {
		return 1, d
	}
	c, s := Digits(n)
	return c + 1, s + d
}

// Balance recurses in a loop, a switch and a condition.
//
//lean:decreases len(s)
func Balance(s string, open int) bool {
	if open < 0 {
		return false
	}
	for i, r := range s {
		switch r {
		case '(', 'a':
			return Balance(s[i+1:], open+1)
		case ')', 'b':
			if open > 0 && Balance(s[i+1:], open-1) {
				return true
			}
			return false
		}
	}
	return open == 0
}

// Literal calls itself in a function literal, which reads the measure of the
// call that made it.
//
//lean:decreases n
func Literal(n int) int {
	if n <= 0 {
		return 1
	}
	f := func(k int) int { return Literal(k-1) + k }
	return f(n) + f(n-1)
}

type tally struct{ calls, sum int }

//lean:decreases n
func (t *tally) add(n int, more ...int) {
	if n <= 0 {
		return
	}
	t.calls++
	for _, m := range more {
		t.sum += m
	}
	t.add(n-1, n, t.calls)
}

// Tally writes through the receiver of a recursive method.
func Tally(n int) (int, int) {
	var t tally
	t.add(n)
	return t.calls, t.sum
}

// Panics divides by zero at the end of the recursion.
//
//lean:decreases n
func Panics(n uint8) int {
	if n > 16 {
		return 0
	}
	if n%2 == 1 && n > 2 {
		return 100/int(n-3) + Panics(n-1)
	}
	if n < 1 {
		return 1
	}
	return Panics(n - 1)
}

// Wrong has a measure that does not get smaller, but Go returns.
//
//lean:decreases n
func Wrong(n int) int {
	if n >= 5 {
		return n
	}
	return Wrong(n + 1)
}

// Never does not end below 0: a fatal stack overflow in Go.
//
//lean:decreases n
func Never(n int) string {
	if n == 0 {
		return fmt.Sprintf("%d", n)
	}
	return Never(n - 1)
}

// placeholderOn has the name of a function of the Lean library that the model
// of a recursive call uses: the model must call this one.
//
//lean:decreases n
func placeholderOn(s string, n int) string {
	if n <= 0 {
		return s
	}
	return placeholderOn(s+"x", n-1)
}
