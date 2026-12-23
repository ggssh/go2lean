// Package depbody uses package depin only in bodies that cannot be inlined, so
// its export data does not refer to depin (issue #845).
package depbody

import "example.com/fmtcross/depin"

type (
	INamed interface{ Named() int }
	IAnon  interface{ Anon() int }
	ILocal interface{ Local() int }
	IPure  interface{ Pure() int }
)

//lean:trusted
//go:noinline
func Named() INamed { return depin.Named{} }

//lean:trusted
//go:noinline
func Anon() IAnon { return depin.MkAnon().(IAnon) }

//lean:trusted
//go:noinline
func Local() ILocal { return depin.MkLocal().(ILocal) }

//lean:trusted
//go:noinline
func Pure() IPure { return depin.Pure{} }

//lean:trusted
//go:noinline
func Any() any { return depin.A{} }

// Keep does not print v.
//
//lean:ensures result == 1
func Keep(v any) int { return 1 }
