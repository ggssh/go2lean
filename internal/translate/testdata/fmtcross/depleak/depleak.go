// Package depleak has a method Write that gives an error with its argument in
// it (issue #912).
package depleak

type E []byte

func (E) Error() string { return "" }

type W struct{}

func (W) Write(p []byte) (int, error) { return 0, E(p) }
