// Package depshowerr prints an error.
package depshowerr

import "fmt"

//lean:ensures true
func Show(e error) { fmt.Println(e) }
