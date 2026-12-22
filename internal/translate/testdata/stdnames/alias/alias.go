// Package alias imports a local package under the name errors, and the
// standard one under another name (issue #841).
package alias

import (
	stderrors "errors"

	"example.com/stdnames/errors"
)

//lean:ensures result == false
func Local() bool { return errors.As(nil, 2) }

func Std(err error) bool { return stderrors.Is(err, nil) }
