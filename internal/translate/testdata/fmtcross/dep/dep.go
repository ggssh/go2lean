// Package dep gives a value of a type that is local to a function (issue
// #809): the fmt guard of a package that prints it must see that type.
package dep

var N int

type I interface{ Foo() int }

type A struct{}

func (A) String() string { N++; return "a" }

type B struct{}

func (B) Foo() int { return 1 }

//lean:trusted
func New() I {
	type L struct {
		A
		B
	}
	return L{}
}

func Count() int { return N }
