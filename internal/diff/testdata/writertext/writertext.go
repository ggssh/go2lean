package writertext

import (
	"bytes"
	"fmt"
	"strings"
)

type Label string

func (v Label) String() string { return "[" + string(v) + "]" }

type Both string

func (v Both) Error() string  { return "failure " + string(v) }
func (v Both) String() string { return "ignored" }
func Buffer() string {
	var b bytes.Buffer
	fmt.Fprint(&b, Label("hi\xff"))
	return b.String()
}
func Builder() string {
	var b strings.Builder
	fmt.Fprint(&b, Both("text"))
	return b.String()
}
