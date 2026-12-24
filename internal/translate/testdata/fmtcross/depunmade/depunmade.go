// Package depunmade has an error type with memory in it, and makes no such
// value.
package depunmade

type E struct{ Path []string }

func (*E) Error() string { return "" }
