package app

import (
	"context"
	"encoding/json"
)

type E struct{ v context.Context }

func (*E) Error() string { return "" }

type jm []int

// The library can call MarshalJSON, which puts m in an error: the analysis of
// the two functions must end.
func (m jm) MarshalJSON() ([]byte, error) {
	x := &E{context.WithValue(context.Background(), 1, []int(m))}
	return nil, x
}

//lean:trusted
func Mk(s []int) error { s[0] = 1; _, e := json.Marshal(jm(s)); return e }
