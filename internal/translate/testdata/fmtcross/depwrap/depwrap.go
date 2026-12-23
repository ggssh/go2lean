// Package depwrap puts a value of package depshowfield in a type of package
// depholder (issue #853).
package depwrap

import (
	"example.com/fmtcross/depholder"
	"example.com/fmtcross/depshowfield"
)

//lean:trusted
//go:noinline
func Field() depshowfield.IField { return depholder.Field{E: depshowfield.A{}} }
