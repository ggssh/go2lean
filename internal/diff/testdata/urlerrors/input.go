package urlerrors

import (
	"errors"
	"net/url"
)

// ParseCause distinguishes the single cause of a parse error from both
// a successful parse and a flat error. It exercises the translator too.
func ParseCause(raw string) (string, string, bool) {
	_, err := url.Parse(raw)
	if err == nil {
		return "", "", false
	}
	cause := errors.Unwrap(err)
	if cause == nil {
		return err.Error(), "", false
	}
	return err.Error(), cause.Error(), errors.Unwrap(cause) == nil
}

func InvalidEscape() bool {
	_, err := url.Parse("%")
	return errors.Unwrap(err) == nil
}

func Query(s string) (string, string) {
	v, err := url.QueryUnescape(s)
	if err != nil {
		return v, err.Error()
	}
	return v, ""
}

func Path(s string) (string, string) {
	v, err := url.PathUnescape(s)
	if err != nil {
		return v, err.Error()
	}
	return v, ""
}

// FragmentFailure exercises the branch that includes the fragment in
// the outer error. InvalidHost fails earlier and omits the fragment.
func FragmentFailure() (string, string, bool) {
	return ParseCause("https://a/b#%x")
}

func InvalidHost() (string, string, bool) {
	return ParseCause("https://[::1]:bad/x#ignored")
}
