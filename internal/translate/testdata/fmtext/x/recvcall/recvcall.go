// Package recvcall is of another module than its user.
package recvcall

type R struct {
	s string
	n *R
}

func (r *R) text() string { return r.s }

func (r *R) Error() string { return r.n.text() }

func Get() error { return &R{} }
