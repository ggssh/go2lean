// Package fmtanon prints values of structs with no name that implement an
// interface through an embedded field, and that fmt prints with a String that
// writes a variable (issue #819). Hid, Pure and EmbP are not in the errors.
package fmtanon

import "fmt"

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type AP struct{}

func (*AP) String() string { N++; return "ap" }

type P struct{}

func (P) String() string { return "p" }

type (
	IField interface{ Field() int }
	IProm  interface{ Prom() int }
	IUnex  interface{ Unex() int }
	IPtr   interface{ Ptr() int }
	IPtrS  interface{ PtrS() int }
	IRange interface{ Range() int }
	IClos  interface{ Clos() int }
	IGen   interface{ Gen() int }
	IEmb   interface{ Emb() int }
	IEmbP  interface{ EmbP() int }
	IHid   interface{ Hid() int }
	IPure  interface{ Pure() int }
)

type (
	BField struct{}
	BProm  struct{}
	BUnex  struct{}
	BPtr   struct{}
	BPtrS  struct{}
	BRange struct{}
	BClos  struct{}
	BGen   struct{}
	BEmb   struct{}
	BEmbP  struct{}
	BHid   struct{}
	BPure  struct{}
)

func (BField) Field() int { return 1 }
func (BProm) Prom() int   { return 1 }
func (BUnex) Unex() int   { return 1 }
func (*BPtr) Ptr() int    { return 1 }
func (BPtrS) PtrS() int   { return 1 }
func (BRange) Range() int { return 1 }
func (BClos) Clos() int   { return 1 }
func (BGen) Gen() int     { return 1 }
func (BEmb) Emb() int     { return 1 }
func (BEmbP) EmbP() int   { return 1 }
func (BHid) Hid() int     { return 1 }
func (BPure) Pure() int   { return 1 }

type a struct{}

func (a) String() string { N++; return "a" }

//lean:trusted
func Field() IField {
	return struct {
		BField
		V A
	}{}
}

// Prom gives a struct that has the String of A.
//
//lean:trusted
func Prom() IProm {
	return struct {
		BProm
		A
	}{}
}

// Unex gives a struct that has the String of an unexported field.
//
//lean:trusted
func Unex() IUnex {
	return struct {
		BUnex
		a
	}{}
}

// Ptr gives a pointer: only the pointer has the method Ptr.
//
//lean:trusted
func Ptr() IPtr {
	return &struct {
		BPtr
		V A
	}{}
}

// PtrS gives a pointer that has the String of AP.
//
//lean:trusted
func PtrS() IPtrS {
	return &struct {
		BPtrS
		AP
	}{}
}

// Range assigns an element: no expression has its type.
//
//lean:trusted
func Range() (i IRange) {
	xs := make([]struct {
		BRange
		V A
	}, 1)
	for _, i = range xs {
	}
	return i
}

//lean:trusted
func Clos() IClos {
	return func() IClos {
		type S = struct {
			BClos
			V A
		}
		return S{}
	}()
}

type E[T any] struct{ V T }

// Gen has the field through a generic type.
//
//lean:trusted
func Gen() IGen {
	return struct {
		BGen
		E[A]
	}{}
}

type inner struct{ V A }

// Emb embeds a struct with an unexported name: fmt calls the methods of its
// exported fields.
//
//lean:trusted
func Emb() IEmb {
	return struct {
		BEmb
		inner
	}{}
}

// EmbP embeds a pointer to it: fmt does not follow it.
//
//lean:trusted
func EmbP() IEmbP {
	return struct {
		BEmbP
		*inner
	}{inner: &inner{}}
}

// Pair gives the value of Field as the second of two results.
//
//lean:trusted
func Pair() (int, IField) { return 1, Field() }

// Hid has the field unexported: fmt does not call its methods.
//
//lean:trusted
func Hid() IHid {
	return struct {
		BHid
		v A
	}{}
}

//lean:trusted
func Pure() IPure {
	return struct {
		BPure
		V P
	}{}
}

type BIn struct{}

func (BIn) In() int { return 1 }

type IIn interface{ In() int }

// In gives a field of a struct: the type of the field has no name.
//
//lean:trusted
func In() IIn {
	type z struct {
		F struct {
			BIn
			V A
		}
	}
	return z{}.F
}

//lean:ensures result == old(N)
func Run() int {
	fmt.Println(Field())
	fmt.Println(Prom())
	fmt.Println(Unex())
	fmt.Println(Ptr())
	fmt.Println(PtrS())
	fmt.Println(Range())
	fmt.Println(Clos())
	fmt.Println(Gen())
	fmt.Println(Emb())
	fmt.Println(Pair())
	fmt.Println(In())
	return N
}

//lean:ensures true
func OK() {
	fmt.Println(Hid())
	fmt.Println(Pure())
	fmt.Println(EmbP())
}
