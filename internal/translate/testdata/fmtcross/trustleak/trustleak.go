// Package trustleak has a //lean:trusted function that gives an error with the
// memory of its parameter, which a method of another package puts there (issue
// #912).
package trustleak

import (
	"bufio"

	"example.com/fmtcross/depleak"
)

//lean:trusted
func Mk(s []byte) error {
	w := bufio.NewWriterSize(depleak.W{}, 16)
	_, err := w.Write(s)
	return err
}
