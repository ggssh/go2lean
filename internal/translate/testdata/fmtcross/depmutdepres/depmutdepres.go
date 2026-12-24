// Package depmutdepres is for package srcmutdepres.
package depmutdepres

import (
	"os"
)

func Open() error { _, err := os.Stat("/nope"); return err }
