// Package depholder has types with an interface field (issue #853).
package depholder

import "example.com/fmtcross/depkey"

type Loud interface{ Loud() depkey.Key }

type Quiet interface{ Quiet() int }

type Field struct{ E Loud }

func (Field) Field() int { return 1 }

type Pure struct{ E Quiet }

func (Pure) Pure() int { return 1 }

type Err struct{ E Loud }

func (Err) Error() string { return "err" }
