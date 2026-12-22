package leanmatrix

import (
	"fmt"
	"html"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

func TestHTMLEscapeString(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	res, err := translate.Sources(map[string][]byte{"escape.go": []byte(`package htmlescape
import entities "html"
func Escape(s string) string { return entities.EscapeString(s) }
`)}, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}

	inputs := []string{
		"",
		"plain ASCII and 日本語",
		`<p title="a & b">it's &amp; &#39; &lt;</p>`,
		"&\xff<\xe2\x82'>\x00\"\x80&",
		strings.Repeat("<&>\"'", 20),
	}
	var allBytes [256]byte
	for i := range allBytes {
		allBytes[i] = byte(i)
		inputs = append(inputs, string(allBytes[i:i+1]))
	}
	inputs = append(inputs, string(allBytes[:]))

	var lean strings.Builder
	lean.WriteString(res.Gen)
	lean.WriteString(`
open Go2Lean Std.WP

example (s : GoString) :
    ⦃ 5 * s.size < 2 ^ 63 ⦄ htmlescape.Escape s
    ⦃ fun r => r.data.toList = Html.escapeBytes s.data.toList ⦄ := by
  vcgen [htmlescape.Escape]
  have h := Html.escapeBytes_length_le s.data.toList
  simp only [Array.length_toList] at h
  exact Nat.lt_of_le_of_lt h (by assumption)

private def agrees (input expected : List UInt8) : Bool :=
  match htmlescape.Escape (GoString.ofBytes input) with
  | .ok output => output.data.toList == expected
  | .error _ => false
`)
	leanList := func(s string) string {
		return strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ")
	}
	for _, input := range inputs {
		fmt.Fprintf(&lean, "#guard agrees %s %s\n", leanList(input), leanList(html.EscapeString(input)))
	}
	file := filepath.Join(t.TempDir(), "escape.lean")
	if err := os.WriteFile(file, []byte(lean.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", file)
	cmd.Dir = "../../.."
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("Lean comparison: %v\n%s", err, out)
	}
}
