// Package trustgive has //lean:trusted functions that return an error with the
// memory of the parameter. A method of this package makes the error, and only
// another package gives the value to the library (issue #912).
package trustgive

import "example.com/fmtcross/depgive"

type my []int

func (my) Error() string { return "" }

type jm []int

func (m jm) MarshalJSON() ([]byte, error) { return nil, my(m) }

type myb []byte

func (myb) Error() string { return "" }

// wb gives the error, pb puts it in a variable, and sk keeps the bytes.
type wb struct{}

func (wb) Write(p []byte) (int, error) { return 0, myb(p) }

type pb struct{ m *myb }

func (w pb) Write(p []byte) (int, error) { *w.m = myb(p); return len(p), nil }

type sk struct{ p []byte }

func (w *sk) Write(p []byte) (int, error) { w.p = p; return len(p), nil }

//lean:trusted
func Any(s []int) error { s[0] = 1; return depgive.Any(jm(s)) }

//lean:trusted
func Two(s []int) error { s[0] = 1; return depgive.Two(jm(s)) }

//lean:trusted
func Gen(s []int) error { s[0] = 1; return depgive.Gen(jm(s)) }

//lean:trusted
func Iface(s []int) error { s[0] = 1; return depgive.Iface(jm(s)) }

//lean:trusted
func Many(s []int) error { s[0] = 1; return depgive.Many(jm(s)) }

//lean:trusted
func Struct(s []int) error { s[0] = 1; return depgive.Struct(jm(s)) }

//lean:trusted
func Method(s []int) error { s[0] = 1; return depgive.Method(jm(s)) }

//lean:trusted
func Do(s []int) error { s[0] = 1; return depgive.S{jm(s)}.Do() }

//lean:trusted
func Write(s []byte) error { s[0] = 1; return depgive.Write(wb{}, s) }

//lean:trusted
func Copy(s []byte) error { s[0] = 1; return depgive.Copy(wb{}, s) }

//lean:trusted
func Put(s []byte) error { s[0] = 1; var m myb; depgive.Only(pb{&m}, s); return m }

//lean:trusted
func Keep(s []byte) error { s[0] = 1; w := &sk{}; depgive.Only(w, s); return myb(w.p) }

//lean:trusted
func KeepCopy(s []byte) error { s[0] = 1; w := &sk{}; depgive.Copy(w, s); return myb(w.p) }

// These do not write s.

//lean:trusted
func ReadAny(s []int) error { return depgive.Any(jm(s)) }

//lean:trusted
func ReadWrite(s []byte) error { return depgive.Write(wb{}, s) }

//lean:trusted
func ReadCopy(s []byte) error { return depgive.Copy(wb{}, s) }

//lean:trusted
func ReadKeep(s []byte) error { w := &sk{}; depgive.Only(w, s); return myb(w.p) }
