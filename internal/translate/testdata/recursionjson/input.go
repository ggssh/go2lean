package recursionjson

import "encoding/json"

//lean:requires n >= 0 && n%2 == 0
//lean:decreases n
func down(n int) int {
	if n == 0 {
		return 0
	}
	return down(n - 2)
}

type T struct{ N int }

//lean:requires t.N == 4
func (t T) MarshalText() ([]byte, error) {
	down(t.N)
	return []byte("x"), nil
}

// H never returns: json.Marshal calls MarshalText, and down(3) has no end.
//
//lean:may_panic
//lean:ensures result == 1
func H() int {
	_, err := json.Marshal(T{3})
	if err != nil {
		return 1
	}
	return 1
}
