package translate

import (
	"strings"
	"testing"
)

func TestOmittedPackageStorageEscapes(t *testing.T) {
	tests := map[string]string{
		"trusted body with reason": `var data = []int{1}
   //lean:trusted external helper
   func Expose(out func([]int)) { out(data) }`,
		"omitted call to def": `var data = []int{1}
   //lean:def 0
   func Spec(x []int) int { x[0]=2; return 0 }
   func Leak() { Spec(data) }`,
		"omitted def body": `var data = []int{1}
			//lean:def 0
			func Expose(out func([]int)) int { out(data); return 0 }`,
		"second name": `var unused, data = 0, []int{1}
			func Expose() []int { return data }`,
		"generic receiver write": `type Table[T any] []T
			var data = []int{1}
			func (r Table[T]) Touch() { data[0] = 2 }`,
		"array view": `var data = [1]int{1}
			func Expose() []int { return data[:] }`,
		"return slice": `var data = []int{1, 2, 3}
			func Expose() []int { return data }`,
		"return map": `var data = map[int]int{0: 1}
			func Expose() map[int]int { return data }`,
		"return pointer": `var data = []int{1, 2, 3}
			func Expose() *int { return &data[0] }`,
		"forward result": `var data = []int{1, 2, 3}
			func subslice(s []int) []int { return s[1:] }
			func Expose() []int { return subslice(data) }`,
		"store into parameter": `var data = []int{1, 2, 3}
			func Expose(dst *[]int) { *dst = data }`,
		"store into package variable": `var data = []int{1, 2, 3}
			var Shared []int
			func Expose() { Shared = data }`,
		"pass to callback": `var data = []int{1, 2, 3}
			func Expose(visit func([]int)) { visit(data) }`,
		"forward to callback": `var data = []int{1, 2, 3}
			func forward(s []int, visit func([]int)) { visit(s) }
			func Expose(visit func([]int)) { forward(data, visit) }`,
		"return closure": `var data = []int{1, 2, 3}
			func Expose() func() []int {
				local := data
				return func() []int { return local }
			}`,
		"return method value": `type table []int
			var data = table{1, 2, 3}
			func (s table) change() { s[0] = 9 }
			func Expose() func() { return data.change }`,
	}
	for name, src := range tests {
		t.Run(name, func(t *testing.T) {
			files := map[string][]byte{"input.go": []byte("package p\n" + src + `

//lean:ensures result == 1
func First() int { return data[0] }
`)}
			const diagnostic = "package storage"
			_, err := Sources(files, Options{})
			if err == nil || !strings.Contains(err.Error(), diagnostic) {
				t.Fatalf("want %q, got %v", diagnostic, err)
			}
		})
	}
}

func TestOmittedFunctionsKeepIndependentPackageStorage(t *testing.T) {
	src := `package p

import "slices"

var data = []int{1, 2, 3}
var other = []int{4, 5, 6}

func ExposeOther() []int { return other }
func Copy() []int { return slices.Clone(data) }
func Value() int { return data[0] }
func VisitValue(visit func(int)) { visit(data[0]) }

//lean:ensures result == 1
func First() int { return data[0] }
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"First", "Copy", "Value"} {
		if !strings.Contains(res.Gen, "def "+name) {
			t.Errorf("model does not contain %s:\n%s", name, res.Gen)
		}
	}
}

func TestOmittedErrorStorage(t *testing.T) {
	const declarations = `
type Thing struct{ Text string }
func (t *Thing) Error() string { return t.Text }
func Expose(out func(error)) { out(data); select{} }
//lean:ensures result == "one"
func First() string { return data.Error() }
`
	tests := map[string]string{
		"pointer initializer": `var data error = &Thing{"one"}`,
		"sentinel overwritten by init": `import "errors"
var data error = errors.New("one")
func init() { data = &Thing{"one"} }`,
	}
	for name, setup := range tests {
		t.Run(name, func(t *testing.T) {
			src := "package p\n" + setup + "\n" + declarations
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "package storage") {
				t.Fatalf("want package storage diagnostic, got %v", err)
			}
		})
	}
}

func TestOmittedPackageReaderUses(t *testing.T) {
	const prefix = `package p
import ("crypto/rand"; "io")
var source = rand.Reader
func Set(r io.Reader) { source = r }
//lean:may_panic
func Read() (int, error) {
 var buf [1]byte
 return io.ReadFull(source, buf[:])
}
`
	tests := map[string]struct {
		body   string
		reject bool
	}{
		"direct read": {`func Omitted(){ io.ReadAll(source); select{} }`, false},
		"read-only helper": {`
func consume(r io.Reader) { var buf [1]byte; io.ReadFull((r), buf[:]) }
func Omitted(){ consume((source)); select{} }`, false},
		"checked forwarding helper": {`
func leaf(r io.Reader) {}
//lean:may_panic
func stage(r io.Reader) { leaf(r) }
func Omitted(){ stage(source); select{} }`, false},
		"returned reader": {`func Omitted() io.Reader { return source }`, true},
		"closure captures reader": {`
func Omitted() func() ([]byte,error) { return func() ([]byte,error) { return io.ReadAll(source) } }`, true},
		"helper returns closure": {`
func capture(r io.Reader) func() ([]byte,error) {
 return func() ([]byte,error) { return io.ReadAll(r) }
}
func Omitted() func() ([]byte,error) { return capture(source) }`, true},
		"helper stores reader": {`
var other io.Reader
func store(r io.Reader) { other = r }
func Omitted(){ store(source) }`, true},
		"helper forwards reader": {`
func copyReader(r io.Reader) io.Reader { return r }
func Omitted() io.Reader { return copyReader(source) }`, true},
	}
	for name, test := range tests {
		t.Run(name, func(t *testing.T) {
			res, err := Sources(map[string][]byte{"input.go": []byte(prefix + test.body)}, Options{})
			if test.reject {
				if err == nil || !strings.Contains(err.Error(), "package storage") {
					t.Fatalf("want package storage diagnostic, got %v", err)
				}
			} else if err != nil {
				t.Fatal(err)
			} else if !strings.Contains(res.Gen, "def Read ") {
				t.Fatal("missing the checked Read definition")
			}
		})
	}
}
