// Package embcallee: it calls Error of what it gets.
package embcallee

func Text(err error) int {
	if err != nil {
		_ = err.Error()
	}
	return 1
}
