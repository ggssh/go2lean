package translate

import (
	"strings"
	"testing"
)

// Go may give two allocations of a type of size zero the same address
// (issue #450): `a, b := &Z{}, &Z{}; a != b` is false with Go 1.24 when they
// are in package variables. The heap has distinct addresses, so a contract
// could prove true. Each form of a type of size zero is rejected.
func TestHeapZeroSized(t *testing.T) {
	for name, src := range map[string]string{
		"empty":       "type Z struct{}",
		"array":       "type Z struct{ A [0]int }",
		"named":       "type U struct{}\ntype Z struct{ U U }",
		"nestedarray": "type U struct{}\ntype Z struct{ A [3]U }",
		"nestedstruct": "type U struct{ A [0]string }\n" +
			"type V struct{ U U }\ntype Z struct{ V V; W [2]V }",
	} {
		t.Run(name, func(t *testing.T) {
			const use = "\nvar a, b *Z\n//lean:ensures result\nfunc Fresh() bool { a = &Z{}; b = &Z{}; return a != b }\n"
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n//lean:heap\n" + src + use)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "has size zero") || !strings.Contains(err.Error(), "#450") {
				t.Fatalf("want a size zero error, got %v", err)
			}
		})
	}
}

// A type that is not of size zero keeps its pointers, and a value of size
// zero with no address is not rejected.
func TestHeapNonZeroSized(t *testing.T) {
	const src = `package p
type U struct{}
//lean:heap
type Z struct{ N int; U U; A [0]int }
var a, b *Z
func Fresh() bool { a = &Z{}; b = &Z{}; return a != b }
func Same(x, y U) bool { return x == y }
`
	if _, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{}); err != nil {
		t.Fatal(err)
	}
}

// A struct with a pointer to a value that is not on the heap compares the
// pointed-to values in the model (issue #452).
func TestStructPointerFieldComparison(t *testing.T) {
	const src = `package p
type N struct{ X int }
type S struct{ P *N }
func Same(a, b S) bool { return a == b }
`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "not to a //lean:heap type") {
		t.Fatalf("want a pointer comparison error, got %v", err)
	}
}
