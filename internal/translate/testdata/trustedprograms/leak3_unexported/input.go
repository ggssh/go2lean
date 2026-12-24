package app

import "io"

// A package that imports this one can make the error in a Write method, if the
// type is exported.
type e struct{ S []byte }

func (*e) Error() string { return "" }

//lean:trusted
func Put(w io.Writer, s []byte) error { s[0] = 1; _, err := w.Write([]byte("a")); return err }
