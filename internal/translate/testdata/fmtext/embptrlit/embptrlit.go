// Package embptrlit: as embptr, with a value that this package makes.
package embptrlit

import (
	x "example.org/x/embptrlit"
)

//lean:trusted
func mk() error { return x.Emb{} }

//lean:ensures result == 1
func Run() int {
	a := mk()
	if a != nil {
		_ = a.Error()
	}
	return 1
}
