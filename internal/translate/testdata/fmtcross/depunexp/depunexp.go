// Package depunexp gives values of unexported types that its export data does
// not have: nothing exported uses them, and no function that makes one can be
// inlined (issue #843).
package depunexp

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type P struct{}

func (P) String() string { return "p" }

type (
	IField interface{ Field() int }
	IStr   interface{ Str() int }
	IPtr   interface{ Ptr() int }
	IPure  interface{ Pure() int }
	IHid   interface{ Hid() int }
)

type field struct{ V A }

func (field) Field() int { return 1 }

type str struct{ X int }

func (str) Str() int       { return 1 }
func (str) String() string { N++; return "" }

type ptr struct{ X int }

func (*ptr) Ptr() int       { return 1 }
func (*ptr) String() string { N++; return "" }

type pure struct{ V P }

func (pure) Pure() int { return 1 }

type hid struct{ v A }

func (hid) Hid() int { return 1 }

//lean:trusted
//go:noinline
func Field() IField { return field{} }

//lean:trusted
//go:noinline
func Str() IStr { return str{} }

//lean:trusted
//go:noinline
func Ptr() IPtr { return &ptr{} }

//lean:trusted
//go:noinline
func Pure() IPure { return pure{} }

// Hid has the field unexported: fmt does not call its methods.
//
//lean:trusted
//go:noinline
func Hid() IHid { return hid{} }

func Count() int { return N }
