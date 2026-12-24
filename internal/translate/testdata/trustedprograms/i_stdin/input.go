package app

import "os"
import "bufio"

//lean:trusted
func Get() string { s := bufio.NewScanner(os.Stdin); s.Scan(); return s.Text() }

//lean:ensures true
func Run0() bool { a := Get(); return a == Get() }
