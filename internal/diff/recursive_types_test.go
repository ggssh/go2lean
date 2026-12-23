package diff

import (
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"testing"
	"time"
)

// TestSupportedRecursiveTypes: a type that contains itself has inputs of no
// bound on their depth, so it is not supported, and the walk of it ends
// (issue #831: type T struct{ Kids []T } overflowed the stack).
func TestSupportedRecursiveTypes(t *testing.T) {
	const src = `package p
type Kids struct {
	Kids []Kids
	V    int
}
type ByMap struct{ M map[string]ByMap }
type ByArray struct{ A [2][]ByArray }
type Deep struct{ In struct{ Down []Deep } }
type A struct{ B []B }
type B struct{ A []A }
type Alias = Kids
type Gen[X any] struct{ Kids []Gen[X] }
type Leaf struct{ V int }
type Twice struct{ L, R Leaf; Ls []Leaf; M map[string]Leaf }
type Wrap struct{ T Twice; U []Twice }
type List struct {
	Next *List
	V    int
}
var (
	vKids  Kids
	vMap   ByMap
	vArr   ByArray
	vDeep  Deep
	vA     A
	vB     B
	vAlias Alias
	vGen   Gen[int]
	vLeaf  Leaf
	vTwice Twice
	vWrap  Wrap
	vList  List
)
`
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	conf := types.Config{Importer: importer.Default()}
	pkg, err := conf.Check("p", fset, []*ast.File{f}, nil)
	if err != nil {
		t.Fatal(err)
	}
	typ := func(name string) types.Type { return pkg.Scope().Lookup(name).Type() }
	tests := []struct {
		name string
		want bool
	}{
		{"vKids", false}, {"vMap", false}, {"vArr", false}, {"vDeep", false},
		{"vA", false}, {"vB", false}, {"vAlias", false}, {"vGen", false},
		// A type that is met twice, but not inside itself, is a value.
		{"vLeaf", true}, {"vTwice", true}, {"vWrap", true},
		// A pointer is not a value without ptrs.
		{"vList", false},
	}
	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			done := make(chan bool, 1)
			go func() { done <- supportedPtr(typ(tc.name), true, false) }()
			select {
			case got := <-done:
				if got != tc.want {
					t.Fatalf("supportedPtr(%s) = %v, want %v", tc.name, got, tc.want)
				}
			case <-time.After(20 * time.Second):
				t.Fatalf("supportedPtr(%s) does not end", tc.name)
			}
		})
	}
	// With ptrs, a list node is a value, and a node that also holds itself
	// in a slice is not; both walks end.
	if !supportedPtr(types.NewPointer(typ("List")), true, true) {
		t.Errorf("*List with ptrs: want a value")
	}
}
