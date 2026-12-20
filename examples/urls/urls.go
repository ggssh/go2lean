// Package urls has net/url, for go2lean issue #70. url.Parse, URL.String and
// the other functions are models of the algorithms of Go, which the
// differential test checks on many inputs. The proofs are shallow: Parse gives
// a URL or an error, never both, and no function panics.
package urls

import "net/url"

// Valid tells if the text is a URL.
//
//lean:ensures true
func Valid(raw string) bool {
	_, err := url.Parse(raw)
	return err == nil
}

// Host gives the host name of a URL, or "" if the text is not a URL.
//
//lean:ensures true
func Host(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Hostname()
}

// Port gives the port of a URL, or "".
//
//lean:ensures true
func Port(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Port()
}

// Scheme gives the scheme of a URL, in lower case, or "".
//
//lean:ensures true
func Scheme(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Scheme
}

// Fields gives the path, the query and the fragment of a URL.
//
//lean:ensures true
func Fields(raw string) (string, string, string) {
	u, err := url.Parse(raw)
	if err != nil {
		return "", "", ""
	}
	return u.Path, u.RawQuery, u.Fragment
}

// Strip gives the URL without its query and fragment, or the text itself.
//
//lean:ensures true
func Strip(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return raw
	}
	u.RawQuery = ""
	u.Fragment = ""
	u.RawFragment = ""
	u.ForceQuery = false
	return u.String()
}

// Again gives the text of the URL that the text parses to.
//
//lean:ensures true
func Again(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.String()
}

// UserName gives the user name of a URL, or "".
//
//lean:ensures true
func UserName(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.User.Username()
}

// Secret gives the password of a URL and whether there is one.
//
//lean:ensures true
func Secret(raw string) (string, bool) {
	u, err := url.Parse(raw)
	if err != nil {
		return "", false
	}
	if u.User == nil {
		return "", false
	}
	return u.User.Password()
}

// WithUser sets the user of a URL.
//
//lean:ensures true
func WithUser(raw, name, password string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	u.User = url.UserPassword(name, password)
	return u.String()
}

// Hidden gives the URL with the password removed.
//
//lean:ensures true
func Hidden(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return raw
	}
	if u.User != nil {
		u.User = url.User(u.User.Username())
	}
	return u.String()
}

// Build makes a URL from its parts.
//
//lean:ensures true
func Build(scheme, host, path string) string {
	u := url.URL{Scheme: scheme, Host: host, Path: path}
	return u.String()
}

// QueryEscape escapes a query value.
//
//lean:ensures true
func QueryEscape(s string) string {
	return url.QueryEscape(s)
}

// PathEscape escapes a path segment.
//
//lean:ensures true
func PathEscape(s string) string {
	return url.PathEscape(s)
}

// Unescape reverses QueryEscape, or gives "" and false.
//
//lean:ensures true
func Unescape(s string) (string, bool) {
	r, err := url.QueryUnescape(s)
	if err != nil {
		return "", false
	}
	return r, true
}

// UnescapePath reverses PathEscape, or gives "" and false.
//
//lean:ensures true
func UnescapePath(s string) (string, bool) {
	r, err := url.PathUnescape(s)
	if err != nil {
		return "", false
	}
	return r, true
}

// IsAbs tells if a URL has a scheme.
//
//lean:ensures true
func IsAbs(raw string) bool {
	u, err := url.Parse(raw)
	if err != nil {
		return false
	}
	return u.IsAbs()
}

// Path gives the escaped path of a URL.
//
//lean:ensures true
func Path(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.EscapedPath()
}

// Redacted also covers a nil URL when parsing fails.
//
//lean:ensures true
func Redacted(raw string) string {
	u, _ := url.Parse(raw)
	return u.Redacted()
}

// RedactUser shows both the masked URL and the unchanged original.
//
//lean:ensures !hasPassword ==> result0 == result1
func RedactUser(name, password string, hasPassword bool) (string, string) {
	u := url.URL{Scheme: "https", Host: "example.org", User: url.User(name)}
	if hasPassword {
		u.User = url.UserPassword(name, password)
	}
	return u.Redacted(), u.String()
}

// Resolve gives the target of a relative reference. Both URLs come from Parse.
//
//lean:ensures true
func Resolve(base, ref string) string {
	b, err := url.Parse(base)
	if err != nil {
		return ""
	}
	r, err := url.Parse(ref)
	if err != nil {
		return ""
	}
	return b.ResolveReference(r).String()
}

// Join parses base and appends two escaped path elements. The flag reports
// whether the base parsed successfully. Each input is limited to 1 MiB.
//
//lean:requires len(base) <= 1048576 && len(dir) <= 1048576 && len(file) <= 1048576
//lean:ensures !result1 ==> result0 == ""
func Join(base, dir, file string) (string, bool) {
	u, err := url.Parse(base)
	if err != nil {
		return "", false
	}
	return u.JoinPath(dir, file).String(), true
}

// JoinLiteral starts with a decoded path and appends an escaped element.
// The joined URL retains the original host.
//
//lean:requires len(host) <= 1048576 && len(path) <= 1048576 && len(elem) <= 1048576
//lean:ensures result1 == host
func JoinLiteral(host, path, elem string) (string, string) {
	u := url.URL{Scheme: "https", Host: host, Path: path}
	v := u.JoinPath(elem)
	return v.String(), v.Host
}
