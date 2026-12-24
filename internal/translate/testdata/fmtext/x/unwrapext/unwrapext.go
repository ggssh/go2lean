// Package unwrapext: it writes the slice that Unwrap gives.
package unwrapext

func Put[E any](e any, v E) { e.(interface{ Unwrap() []E }).Unwrap()[0] = v }
