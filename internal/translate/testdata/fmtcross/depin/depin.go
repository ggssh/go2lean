// Package depin gives values of types that only the bodies of package depbody
// use (issue #845).
package depin

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type P struct{}

func (P) String() string { return "p" }

type (
	Named  struct{ V A }
	BAnon  struct{}
	BLocal struct{}
	Pure   struct{ V P }
)

func (Named) Named() int  { return 1 }
func (BAnon) Anon() int   { return 1 }
func (BLocal) Local() int { return 1 }
func (Pure) Pure() int    { return 1 }

//lean:trusted
func MkAnon() any {
	return struct {
		BAnon
		V A
	}{}
}

//lean:trusted
func MkLocal() any {
	type L struct {
		BLocal
		V A
	}
	return L{}
}

func Count() int { return N }
