// Package depmutdep is for package srcmutdep.
package depmutdep

import (
	"io/fs"
)

func Mut(err, b error) { err.(*fs.PathError).Err = b }
