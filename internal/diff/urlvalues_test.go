package diff

import (
	"fmt"
	"net/url"
	"path/filepath"
	"strings"
	"testing"
)

// TestURLValues compares parsed fields and errors with Go, including the
// raw semicolon error that takes precedence over earlier malformed escapes.
// Encoding exercises key sorting and the order of all values for each key.
func TestURLValues(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.UrlValues
open Go2Lean

def checkQuery (q encoded msg first added replaced deleted : GoString) (has : Bool) : Bool :=
  let key := GoString.ofString "a"
  let value := GoString.ofString "+ /"
  let check : GoM Bool := do
    let (m, err) ← Std.urlParseQuery q
    let fromURL ← Std.urlQuery { RawQuery := q }
    let afterAdd ← Std.urlValuesAdd m key value
    let afterSet ← Std.urlValuesSet afterAdd key value
    let afterDel ← Std.urlValuesDel afterSet key
    return m.live && fromURL.live && (err.isNone == (msg.size == 0)) &&
      Err.textOf err == msg && (← Std.urlValuesGet m key) == first &&
      (← Std.urlValuesHas m key) == has && (← Std.urlValuesEncode m) == encoded &&
      (← Std.urlValuesEncode fromURL) == encoded && (← Std.urlValuesEncode afterAdd) == added &&
      (← Std.urlValuesEncode afterSet) == replaced && (← Std.urlValuesEncode afterDel) == deleted &&
      !(← Std.urlValuesHas afterDel key)
  check.toOption == some true

#guard !(Std.urlValuesAdd default default default).toBool
#guard !(Std.urlValuesSet default default default).toBool
#guard (Std.urlValuesGet default default).toOption == some default
#guard (Std.urlValuesHas default default).toOption == some false
#guard (Std.urlValuesDel default default).toOption.map GoMap.live == some false
#guard (Std.urlValuesEncode default).toOption == some default
def emptyValues : UrlValues := GoMap.ofList [(default, default)]
#guard (Std.urlValuesGet emptyValues default).toOption == some default
#guard (Std.urlValuesHas emptyValues default).toOption == some true
#guard (Std.urlValuesEncode emptyValues).toOption == some default
`)
	lit := func(s string) string { return stringValue(s).leanLit }
	for _, prefix := range []string{"", "a=&a=second&", "%61=one&b=2&a=three&", "z&Z&%FF=raw&"} {
		for _, tail := range []string{"", "&&", "a", "a=b=c", "=empty+key", "%26=%3B", "a=+%2B%20", "a=%zz&b=ok", "%G&%H", "%zz&k=;bad&a=ok", "a=;&b=%GG", "é=界&\x00=x"} {
			query := prefix + tail
			values, parseErr := url.ParseQuery(query)
			msg := ""
			if parseErr != nil {
				msg = parseErr.Error()
			}
			encoded := values.Encode()
			if got := (&url.URL{RawQuery: query}).Query().Encode(); got != encoded {
				t.Fatalf("URL.Query(%q) = %q, ParseQuery returned %q", query, got, encoded)
			}
			first, has := values.Get("a"), values.Has("a")
			values.Add("a", "+ /")
			added := values.Encode()
			values.Set("a", "+ /")
			replaced := values.Encode()
			values.Del("a")
			fmt.Fprintf(&src, "#guard checkQuery %s %s %s %s %s %s %s %t\n",
				lit(query), lit(encoded), lit(msg), lit(first), lit(added), lit(replaced), lit(values.Encode()), has)
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("net/url.Values: %v\n%s", err, out)
	}
}
