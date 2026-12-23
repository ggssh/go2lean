// Package wraps has a String method that calls Error of an interface, and no
// other type (issue #731).
package wraps

// Wrap calls Error through the interface.
type Wrap struct{ Err error }

func (w Wrap) String() string { return "[" + w.Err.Error() + "]" }
