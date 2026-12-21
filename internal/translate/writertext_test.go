package translate

import (
	"strings"
	"testing"
)

func TestConstantWriterTextLimits(t *testing.T) {
	for _, tc := range []struct{ name, method, call string }{
		{"nonconstant", "return string(s)", "fmt.Fprint(&b,S(x))"},
		{"other body", "return string(s)[1:]", `fmt.Fprint(&b,S("x"))`},
		{"several operands", "return string(s)", `fmt.Fprint(&b,S("x"),S("y"))`},
		{"different verb", "return string(s)", `fmt.Fprintf(&b,"%T",S("x"))`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := `package p
import ("bytes";"fmt")
type S string
func (s S) String() string { ` + tc.method + ` }
func Show(x string) string {
  var b bytes.Buffer
  ` + tc.call + `
  return b.String()
}`
			result, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(result.Gen, "fmtOpaque") {
				t.Fatal("argument lost its opaque formatting restriction")
			}
		})
	}
}
