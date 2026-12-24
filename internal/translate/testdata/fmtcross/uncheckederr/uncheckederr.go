// Package uncheckederr: it has no contract, so no one checks that Error does not panic.
package uncheckederr

type E struct{ N int }

func (e E) Error() string { return string(rune(1 / e.N)) }
