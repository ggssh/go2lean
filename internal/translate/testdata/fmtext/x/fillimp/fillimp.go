// Package fillimp puts memory in a value of a type that it does not know.
package fillimp

import "reflect"

func Fill(x any, s []int) { reflect.ValueOf(x).Elem().Field(0).Set(reflect.ValueOf(s)) }

func Kind(n int) int { return n }
