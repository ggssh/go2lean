// Package deplastvar writes an error variable of the standard library for package
// lastvardep (issue #1046).
package deplastvar

import "path/filepath"

func Set(err error) { filepath.ErrBadPattern = err }
