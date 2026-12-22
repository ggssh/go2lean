package recursiondrop

import "encoding/json"

// The contract of Kept does not reach the others: the functions of a cycle
// that does not translate are left out together, also those that translate.
//
//lean:ensures result == 1
func Kept() int { return 1 }

func even(n int) bool { return n == 0 || odd(n-1) }

func odd(n int) bool { return n != 0 && even(n-1) }

func user() bool { return even(4) }

func userOdd() bool { return odd(3) }

type shape interface{ sides() int }

type square struct{ n int }

func (s square) sides() int { return s.n }

// evenSides needs the dispatcher of the method sides, and it is left out: the
// dispatcher comes with sideCount, not here.
func evenSides(s shape, n int) bool { return s.sides() == n || oddSides(s, n-1) }

func oddSides(s shape, n int) bool { return s.sides() != n && evenSides(s, n-1) }

func sideCount(s shape) int { return s.sides() }

//lean:ensures true
func Sides(n int) int { return sideCount(square{n}) }

type selfText struct{ n int }

// MarshalText calls itself through json.Marshal.
func (s selfText) MarshalText() ([]byte, error) { return json.Marshal(s) }
