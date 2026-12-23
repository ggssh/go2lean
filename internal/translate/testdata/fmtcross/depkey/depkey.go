// Package depkey has a type for a method of an interface. The type checks of two
// packages have two copies of it, so types.Implements cannot compare the
// methods (issue #853).
package depkey

type Key int
