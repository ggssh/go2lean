// Package depany puts its argument in a struct, and has no String or Error.
package depany

import ()

type S struct{ V any }

func F(v any) any { return S{v} }
