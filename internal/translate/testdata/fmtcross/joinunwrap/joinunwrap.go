// Package joinunwrap: it prints the errors inside an error.
package joinunwrap

import (
	"fmt"
)

//lean:trusted
func Show(e error) {
	if u, ok := e.(interface{ Unwrap() []error }); ok {
		fmt.Println(u.Unwrap()[0])
	}
}
