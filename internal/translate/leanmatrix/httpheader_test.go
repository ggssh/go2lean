package leanmatrix

import (
	"fmt"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestHTTPCanonicalHeaderKey(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	res, err := translate.Sources(map[string][]byte{"header.go": []byte(`package httpheader
import web "net/http"
const name = "x-REQUEST"
var requestID = web.CanonicalHeaderKey(name + "-iD")
var invalid = web.CanonicalHeaderKey("x-\xffKey")
func Canonical(s string) string { return web.CanonicalHeaderKey(s) }
func RequestID() string { return requestID }
func Invalid() string { return invalid }
`)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}

	var lean strings.Builder
	lean.WriteString(res.Gen)
	lean.WriteString(`
open Go2Lean Std.WP

example (s : GoString) :
    ⦃ True ⦄ httpheader.Canonical s
    ⦃ fun r => r.data.toList = HttpHeader.canonicalBytes s.data.toList ⦄ := by
  vcgen [httpheader.Canonical]

private def agrees (r : GoM GoString) (expected : List UInt8) : Bool :=
  match r with
  | .ok output => output.data.toList == expected
  | .error _ => false
`)
	leanList := func(s string) string {
		return strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ")
	}
	fmt.Fprintf(&lean, "#guard agrees httpheader.RequestID %s\n", leanList(http.CanonicalHeaderKey("x-REQUEST-iD")))
	fmt.Fprintf(&lean, "#guard agrees httpheader.Invalid %s\n", leanList(http.CanonicalHeaderKey("x-\xffKey")))
	check := func(input string) {
		fmt.Fprintf(&lean, "#guard agrees (httpheader.Canonical (GoString.ofBytes %s)) %s\n",
			leanList(input), leanList(http.CanonicalHeaderKey(input)))
	}
	for _, input := range []string{"", "Content-Type", "a--b-C-", "-a-1B", "x Header", "x:Header", "ÉTé-x", "x-\x00Key", "x-\xffKey", "!#$%&'*+-.^_`|~"} {
		check(input)
	}
	for i := range 256 {
		b := string([]byte{byte(i)})
		check(b)
		check("x-" + b + "KEY")
		check("x-KEY" + b)
	}
	file := filepath.Join(t.TempDir(), "header.lean")
	if err := os.WriteFile(file, []byte(lean.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean comparison: %v\n%s", err, out)
	}
}

func TestHTTPCanonicalHeaderKeyInitializerBoundaries(t *testing.T) {
	for _, tc := range []struct{ name, source string }{
		{"nonconstant argument", `
func input() string { return "x-header" }
var key = http.CanonicalHeaderKey(input())
func Key() string { return key }
`},
		{"written variable", `
var key = http.CanonicalHeaderKey("x-header")
func Change() { key = "other" }
func Key() string { return key }
`},
		{"address taken", `
var key = http.CanonicalHeaderKey("x-header")
func Address() *string { return &key }
`},
		{"exported variable", `
var Key = http.CanonicalHeaderKey("x-header")
`},
		{"local lookalike", `
type local struct{}
func (local) CanonicalHeaderKey(string) string { return "custom" }
var key = (local{}).CanonicalHeaderKey("x-header")
func Key() string { return key }
func StdKey(s string) string { return http.CanonicalHeaderKey(s) }
`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := "package httpheader\nimport \"net/http\"\n" + tc.source
			res, err := translate.Sources(map[string][]byte{"header.go": []byte(src)}, translate.Options{})
			if err == nil || !strings.Contains(err.Error(), "call in") {
				t.Fatalf("expected initializer rejection, got %v\n%s", err, res.Gen)
			}
		})
	}
}
