package app

import "context"

//lean:trusted
func Get(c context.Context, a int) context.Context { return context.WithValue(c, 1, a) }

//lean:ensures true
func Run0() bool {
	a := (Get(context.Background(), 1) == nil)
	return a == (Get(context.Background(), 1) == nil)
}
