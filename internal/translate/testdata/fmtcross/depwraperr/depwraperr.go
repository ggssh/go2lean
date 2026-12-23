// Package depwraperr has an error type that only it sees, and that wraps an
// error.
package depwraperr

type wrap struct{ err error }

func (w wrap) Error() string {
	if w.err == nil {
		return ""
	}
	return w.err.Error()
}

func Num() int { return 1 }
