package fprintbuf

import (
	"bytes"
	"fmt"
	"os"
	"strings"
)

// The arguments of fmt.Fprint* to a buffer that have a model (issue #790).

func Basic(n int, u uint8, s string, ok bool, f float64) string {
	var b strings.Builder
	fmt.Fprint(&b, n, u, s, ok, f)
	fmt.Fprintln(&b, n, 1, "x")
	fmt.Fprintf(&b, "%d %s", n, s)
	return b.String()
}

func Err(err error) string {
	var b bytes.Buffer
	fmt.Fprint(&b, err)
	fmt.Fprintln(&b, err)
	fmt.Fprintf(&b, "%v %5s", err, err)
	return b.String()
}

func Quoted(p []byte) string {
	var b bytes.Buffer
	fmt.Fprintf(&b, "%q", p)
	return b.String()
}

// nil has one text for each verb.
func Nil() string {
	var b bytes.Buffer
	fmt.Fprint(&b, nil)
	fmt.Fprintf(&b, "%v", nil)
	return b.String()
}

type Name string

func (n Name) String() string { return "<" + string(n) + ">" }

func Constant() string {
	var b bytes.Buffer
	fmt.Fprint(&b, Name("a"))
	return b.String()
}

type Point struct{ X int }

// The program cannot read the text that goes to the system, so an argument
// of any type is permitted.
//
//lean:may_panic
func Output(p Point, n Name, args []any) {
	fmt.Println(p, n)
	fmt.Fprint(os.Stdout, p)
	fmt.Println(args...)
}
