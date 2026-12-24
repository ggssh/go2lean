package app

import "io"
import "os"
import "bufio"

var R io.Reader = os.Stdin

//lean:trusted
func Get(r io.Reader) string { s := bufio.NewScanner(r); s.Scan(); return s.Text() }

//lean:ensures true
func Run0() bool { a := Get(R); return a == Get(R) }
