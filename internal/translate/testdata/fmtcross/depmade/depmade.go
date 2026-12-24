// Package depmade makes an error with memory in it.
package depmade

type E struct{ Path []string }

func (*E) Error() string { return "" }

func New(p []string) error { return &E{p} }
