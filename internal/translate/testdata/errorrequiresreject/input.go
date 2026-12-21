package errorrequiresreject

import "fmt"

// The reproducer of issue #657: the model read the Error method of G with
// GoM.valueD for every value, so the panic of G{N: 0} became the text "",
// and Direct was proved.
type G struct{ N int }

//lean:requires g.N != 0
//lean:ensures result == "pos"
func (g G) Error() string {
	x := 10 / g.N
	if x > 0 {
		return "pos"
	}
	return "pos"
}

//lean:ensures result == ""
func Direct() string { var e error = G{N: 0}; return e.Error() }

// An Unwrap method with a precondition.
type W struct {
	N   int
	Err error
}

func (w W) Error() string { return "w" }

//lean:requires w.N > 0
func (w W) Unwrap() error { return w.Err }

//lean:ensures true
func Wrap() error { return W{N: 0, Err: nil} }

// A pointer receiver: more than e != nil is a precondition that the
// instance does not hold.
type P struct{ N int }

//lean:requires p != nil && p.N != 0
func (p *P) Error() string { return fmt.Sprint(10 / p.N) }

//lean:ensures true
func Ptr() error { return &P{N: 0} }

// nil != p is permitted, but a second line is not.
type Q struct{ N int }

//lean:requires nil != q
//lean:requires q.N >= 0
func (q *Q) Error() string { return "q" }

//lean:ensures true
func Two() error { return &Q{N: -1} }
