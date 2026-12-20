package urlresolve

import (
	"net/url"
	"regexp"
	"strings"
)

// Resolve gives the target of a reference.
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

// Join adds path elements to a URL.
func Join(base string, a, b string) string {
	u, err := url.Parse(base)
	if err != nil {
		return ""
	}
	return u.JoinPath(a, b).String()
}

// JoinAll passes a slice of elements.
func JoinAll(base string, elems []string) string {
	u, err := url.Parse(base)
	if err != nil {
		return ""
	}
	return u.JoinPath(elems...).String()
}

// Wrap puts brackets around each number.
func Wrap(s string) string {
	re, err := regexp.Compile(`[0-9]+`)
	if err != nil {
		return ""
	}
	return re.ReplaceAllStringFunc(s, func(m string) string {
		return "[" + strings.ToUpper(m) + "]"
	})
}

func double(m string) string { return m + m }

// Twice uses a function of the package.
func Twice(s string) string {
	re, err := regexp.Compile(`[0-9]+`)
	if err != nil {
		return ""
	}
	return re.ReplaceAllStringFunc(s, double)
}

// Apply uses a function value.
func Apply(s string, f func(string) string) string {
	re, err := regexp.Compile(`[0-9]+`)
	if err != nil {
		return ""
	}
	return re.ReplaceAllStringFunc(s, f)
}
