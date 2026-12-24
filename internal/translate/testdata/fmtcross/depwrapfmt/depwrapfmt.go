// Package depwrapfmt has an error type that only it sees, and that wraps an
// error, which it prints with fmt: a call of Error() could panic.
package depwrapfmt

import "fmt"

type wrap struct{ err error }

func (w wrap) Error() string {
	if w.err == nil {
		return ""
	}
	return fmt.Sprint(w.err)
}

func Num() int { return 1 }
