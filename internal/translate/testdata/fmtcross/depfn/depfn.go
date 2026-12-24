// Package depfn has functions that print their argument.
package depfn

import (
	"fmt"
)

func Show(v any) { fmt.Println(v) }

func Get() func(any) { return Show }

type T struct{}

func (T) Show(v any) { fmt.Println(v) }

var F func(any) = Show
