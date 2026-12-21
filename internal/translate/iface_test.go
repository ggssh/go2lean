package translate

import (
	"strings"
	"testing"
)

func TestUnmodeledInterfaceConversion(t *testing.T) {
	for _, tc := range []struct {
		name, source, want string
	}{
		{
			name: "buffer grow argument",
			source: `import "bytes"
type grower interface{ Grow(int) }
func grow(g grower) { g.Grow(1024) }
func F() { grow(&bytes.Buffer{}) }
`,
			want: "*bytes.Buffer as the interface grower",
		},
		{
			name: "buffer unread return",
			source: `import "bytes"
type unreadByte interface{ UnreadByte() error }
func F() unreadByte { return &bytes.Buffer{} }
`,
			want: "*bytes.Buffer as the interface unreadByte",
		},
		{
			name: "library value with a matching local type name",
			source: `import "time"
type stringer interface{ String() string }
type Time struct{}
func (Time) String() string { return "local" }
func F(t time.Time) stringer { return t }
`,
			want: "time.Time as the interface stringer",
		},
		{
			name: "typed nil is a pointer value",
			source: `type reader interface{ Read() int }
type device struct{}
func (*device) Read() int { return 1 }
func F() reader { var d *device; return d }
`,
			want: "*device as the interface reader",
		},
		{
			name: "basic value in a defined empty interface",
			source: `type empty interface{}
func F(n int) empty { return n }
`,
			want: "int as the interface empty",
		},
		{
			name: "generic struct value",
			source: `type reader interface{ Read() int }
type device[T any] struct{ n T }
func (device[T]) Read() int { return 1 }
func F(d device[int]) reader { return d }
`,
			want: "device[int] as the interface reader",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := Sources(map[string][]byte{"input.go": []byte("package p\n" + tc.source)}, Options{})
			if err == nil || !strings.Contains(err.Error(), tc.want) || !strings.Contains(err.Error(), "the interface models only nil and non-generic struct values from this package") {
				t.Fatalf("want an interface conversion error for %s, got %v", tc.want, err)
			}
		})
	}
}

func TestModeledInterfaceConversion(t *testing.T) {
	src := `package p
type reader interface{ Read() int }
type device struct{}
func (device) Read() int { return 1 }
type closer interface{ Read() int; Close() }
func (device) Close() {}
func Wrap(d device) reader { return d }
func Widen(c closer) reader { return c }
func Nil() reader { return nil }
`
	out, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"return reader.device d",
		"match c with | .nil => reader.nil | .device v => reader.device v",
		"return reader.nil",
	} {
		if !strings.Contains(out.Gen, want) {
			t.Errorf("missing %q in:\n%s", want, out.Gen)
		}
	}
}
