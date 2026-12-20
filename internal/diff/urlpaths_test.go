package diff

import (
	"fmt"
	"net/url"
	"path/filepath"
	"strings"
	"testing"
)

// TestURLPaths checks both methods directly, including the raw path and
// query flags that a comparison of String() alone can miss.
func TestURLPaths(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Url
open Go2Lean

def parse (s : GoString) : Option URL := (Url.parseURL s).toOption

def agrees (result : GoM (Option URL)) (text path raw : GoString) (force omitHost : Bool) : Bool :=
  match result with
  | .ok (some u) => Url.toBytes u == text.data.toList && u.Path == path &&
      u.RawPath == raw && u.ForceQuery == force && u.OmitHost == omitHost
  | _ => false

#guard (Std.urlResolveReference none (parse (GoString.ofString "a:b"))).toBool
#guard !(Std.urlResolveReference none (parse (GoString.ofString "b"))).toBool
#guard !(Std.urlResolveReference (some default) none).toBool
#guard !(Std.urlJoinPath none default).toBool
`)
	lit := func(s string) string { return stringValue(s).leanLit }
	check := func(call string, want *url.URL) {
		fmt.Fprintf(&src, "#guard agrees (%s) %s %s %s %t %t\n", call,
			lit(want.String()), lit(want.Path), lit(want.RawPath), want.ForceQuery, want.OmitHost)
	}
	for i, base := range []string{"https://u:p@host/a/b?x#f", "x/%2f/y", "mailto:a@b", "", "file:/a//b/"} {
		u, err := url.Parse(base)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(&src, "def base%d := parse %s\n", i, lit(base))
		for _, ref := range []string{"", "?", "#z", "?q", ".", "..", "../../../a", "./a//b/..", "/a/%2e/%2F", "//other/a", "https://h/x/../z", "urn:opaque"} {
			r, err := url.Parse(ref)
			if err != nil {
				t.Fatal(err)
			}
			check(fmt.Sprintf("Std.urlResolveReference base%d (parse %s)", i, lit(ref)), u.ResolveReference(r))
		}
		for _, elems := range [][]string{nil, {""}, {"..", "a//b/"}, {"%2f", "./x y"}, {"%bad", "%zz"}, {"../../.."}, {"é", "\xff"}} {
			var args []string
			for _, e := range elems {
				args = append(args, lit(e))
			}
			check(fmt.Sprintf("Std.urlJoinPath base%d (Slice.ofList [%s])", i, strings.Join(args, ", ")), u.JoinPath(elems...))
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("net/url: %v\n%s", err, out)
	}
}

// TestUserinfoString checks nil separately from an empty name and password.
func TestUserinfoString(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("import Go2Lean.Url\nopen Go2Lean\n")
	for _, ui := range []*url.Userinfo{nil, url.User(""), url.UserPassword("", ""), url.User("a:b@c"), url.UserPassword("é", "p:/?#")} {
		recv := "none"
		if ui != nil {
			pw, present := ui.Password()
			recv = fmt.Sprintf("(some ⟨%s, %s, %t⟩)", stringValue(ui.Username()).leanLit, stringValue(pw).leanLit, present)
		}
		fmt.Fprintf(&src, "#guard (Std.urlUserinfoString %s).toOption == some %s\n", recv, stringValue(ui.String()).leanLit)
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("Userinfo.String: %v\n%s", err, out)
	}
}
