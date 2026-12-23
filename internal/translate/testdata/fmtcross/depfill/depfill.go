// Package depfill puts values of its types in the interface fields of types of
// package depholder, which does not see them (issue #853).
package depfill

import (
	"example.com/fmtcross/depholder"
	"example.com/fmtcross/depkey"
)

var N int

type A struct{}

func (A) Loud() depkey.Key { return 1 }

func (A) String() string { N++; return "a" }

type P struct{}

func (P) Quiet() int { return 1 }

type (
	IField interface{ Field() int }
	IPure  interface{ Pure() int }
)

//lean:trusted
//go:noinline
func Field() IField { return depholder.Field{E: A{}} }

//lean:trusted
//go:noinline
func Pure() IPure { return depholder.Pure{E: P{}} }

func Count() int { return N }
