package translate

import (
	"strings"
	"testing"
)

func TestPackageResultAliases(t *testing.T) {
	const diagnostic = "a result that shares memory with a package variable"
	tests := map[string]string{
		"direct": `var data = []byte("null")
			func Alias() []byte { return data }
			func Read() byte { return data[0] }
			func Change() byte {
				b := Alias()
				b[0] = 'X'
				return Read()
			}`,
		"local": `var data = []byte("null")
			func Alias() []byte { b := data; return b }`,
		"subslice": `var data = []byte("null")
			func Alias() []byte { return data[1:] }`,
		"parenthesized": `var data = []byte("null")
			func Alias() []byte { return (data) }`,
		"named slice": `type Bytes []byte
			var data = Bytes{1}
			func Alias() Bytes { return data }`,
		"nested struct": `var data = []byte("null")
			type Inner struct { B []byte }
			type Outer struct { I Inner }
			func Alias() Outer { return Outer{I: Inner{B: data}} }`,
		"global struct field": `type Wrap struct { B []byte }
			var data = Wrap{B: []byte("null")}
			func Alias() []byte { return data.B }`,
		"wrapper": `var data = []byte("null")
			func unwrap(b []byte) []byte { return b }
			func Alias() []byte { return unwrap(data) }`,
		"named and forwarded results": `var data = []byte("null")
			func First() (n int, b []byte) { b = data; return }
			func Second() (int, []byte) { return First() }
			func Alias() []byte { _, b := Second(); return b }`,
		"map": `var data = map[int]int{1: 2}
			func Alias() map[int]int { return data }
			func Change() int { b := Alias(); b[1] = 3; return data[1] }`,
		"global array view": `var data [4]byte
			func Alias() []byte { return data[:] }`,
		"local alias in a literal": `var data = []byte("null")
			func Change() byte {
				b := (func() []byte { local := data; return local })()
				b[0] = 'X'
				return data[0]
			}`,
	}
	for name, src := range tests {
		t.Run(name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n" + src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), diagnostic) {
				t.Fatalf("want %q, got %v", diagnostic, err)
			}
		})
	}
}

func TestFreshPackageCopies(t *testing.T) {
	src := `package p

import (
	"maps"
	"slices"
)

var data = []byte("null")
var array [4]byte
var entries = map[int]int{1: 2}

func Clone() (b []byte) { b = slices.Clone(data); return }
func MapClone() map[int]int { return maps.Clone(entries) }
func Value() [4]byte { return array }
`
	if _, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{}); err != nil {
		t.Fatal(err)
	}
}

func TestPackageAliasCapturedByLiteral(t *testing.T) {
	src := `package p
var data = []byte("null")
func Read() byte { return data[0] }
func Change() byte {
	outer := data
	b := (func() []byte { local := outer; return local })()
	b[0] = 'X'
	return Read()
}
`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	const want = "a function literal result that shares memory with a captured variable"
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Fatalf("want %q, got %v", want, err)
	}
}
