// Package depreflect puts memory in a value of a type that it does not know (issue
// #912).
package depreflect

import "reflect"

func Fill(x any, s []int) { reflect.ValueOf(x).Elem().Field(0).Set(reflect.ValueOf(s)) }

// New makes a new value of the type that x points to.
func New(x any, s []int) error {
	v := reflect.New(reflect.TypeOf(x).Elem())
	v.Elem().Field(0).Set(reflect.ValueOf(s))
	return v.Interface().(error)
}

func Kind(n int) int { return n }
