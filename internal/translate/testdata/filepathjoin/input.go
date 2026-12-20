package p

import (
	"path"
	"path/filepath"
)

func Both(parts []string) (string, string) {
	return path.Join(parts...), filepath.Join(parts...)
}
