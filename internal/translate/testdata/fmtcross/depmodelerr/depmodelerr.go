// Package depmodelerr has an error type that its model has. Its Error is not
// pure by the rule of the fmt guard (append), but it has no effect.
package depmodelerr

type E struct{ N int }

func (e E) Error() string {
	b := []byte("e")
	b = append(b, '!')
	return string(b)
}

//lean:ensures result != nil
func New(n int) error { return E{N: n} }
