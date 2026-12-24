// Package recvassign is of another module than its user.
package recvassign

type R struct {
	s string
	n *R
}

func (r *R) Error() string {
	r = r.n
	return r.s
}

func Get() error { return &R{} }
