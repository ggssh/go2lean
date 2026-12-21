// Package a prints values of types that it does not see: the types of the
// packages that import it (issue #667).
package a

import "fmt"

func Show[T any](x T) { fmt.Println(x) }

func ShowAny(x any) { fmt.Println(x) }

func ShowErr(err error) { fmt.Println(err) }

func PrintZero[T any]() {
	var z T
	fmt.Println(z)
}

func Call(f func() any) { fmt.Println(f()) }

func Twice(n int) int { return n + n }
