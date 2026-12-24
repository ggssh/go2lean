// Package joindepmk: it makes an error of errors.Join.
package joindepmk

import (
	"errors"
)

func Mk() error { return errors.Join(errors.New("a")) }
