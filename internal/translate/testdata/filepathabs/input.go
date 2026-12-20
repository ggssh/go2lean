package p

import "path/filepath"

func Resolve(p string) string {
	abs, err := filepath.Abs(p)
	if err != nil {
		return ""
	}
	return abs
}

func Twice(p string) bool {
	a, _ := filepath.Abs(p)
	b, _ := filepath.Abs(p)
	return a == b
}
