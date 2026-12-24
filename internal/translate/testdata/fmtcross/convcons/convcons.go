// Package convcons: a conversion of an *os.PathError to a type parameter.
package convcons

import (
	"fmt"
	"os"
)

type Imp[T any] struct{ x int }

var N int

func (i Imp[T]) Error() string {
	N++
	return "imp"
}

type my struct {
	Op, Path string
	Err      error
}

//lean:trusted
func at[P interface{ *my }](p *os.PathError) P { return P(p) }

//lean:trusted
func mk() error {
	_, err := os.Stat("/nope")
	p := err.(*os.PathError)
	q := (*my)(nil)
	q = at[*my](p)
	q.Err = Imp[int]{1}
	return err
}

//lean:ensures result == 0
func Run() int {
	err := mk()
	N = 0
	_ = fmt.Sprint(err)
	return N
}
