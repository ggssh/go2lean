package fprintbufreject

import (
	"bytes"
	"errors"
	"fmt"
	"strings"
)

// Issue #790: the program can read the text of a buffer, so an argument
// whose text the model does not have must not become the same text for each
// value. In Go each function here gives false for two values that differ.

type Code int

func (c Code) String() string {
	if c == 1 {
		return "one"
	}
	return "other"
}

func Stringer(a, b Code) bool {
	var x, y bytes.Buffer
	fmt.Fprint(&x, a)
	fmt.Fprint(&y, b)
	return x.String() == y.String()
}

type Point struct{ X int }

func Struct(a, b Point) bool {
	var x, y strings.Builder
	fmt.Fprintln(&x, a)
	fmt.Fprintln(&y, b)
	return x.String() == y.String()
}

func Format(a, b Point) bool {
	var x, y strings.Builder
	fmt.Fprintf(&x, "%v", a)
	fmt.Fprintf(&y, "%v", b)
	return x.String() == y.String()
}

func Slice(a, b []int) bool {
	var x, y bytes.Buffer
	fmt.Fprint(&x, a)
	fmt.Fprint(&y, b)
	return x.String() == y.String()
}

func Pointer(a, b *bytes.Buffer, s, r Code) {
	fmt.Fprint(a, s)
	fmt.Fprint(b, r)
}

func Spread(a, b []any) bool {
	var x, y bytes.Buffer
	fmt.Fprint(&x, a...)
	fmt.Fprint(&y, b...)
	return x.String() == y.String()
}

func SpreadFormat(a []any) string {
	var x strings.Builder
	fmt.Fprintf(&x, "%v", a...)
	return x.String()
}

func Second(a, b Code) bool {
	var x, y strings.Builder
	fmt.Fprint(&x, "code", a)
	fmt.Fprint(&y, "code", b)
	return x.String() == y.String()
}

// The dynamic type of an error is not in the model.

type E struct{}

func (E) Error() string { return "e" }

func ErrorType() bool {
	var x, y strings.Builder
	fmt.Fprintf(&x, "%T", error(E{}))
	fmt.Fprintf(&y, "%T", errors.New("e"))
	return x.String() == y.String()
}

func ErrorFormat(format string, err error) string {
	var x strings.Builder
	fmt.Fprintf(&x, format, err)
	return x.String()
}
