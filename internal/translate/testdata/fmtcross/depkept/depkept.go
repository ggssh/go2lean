// Package depkept keeps an error that it gets or gives (issue #1046).
package depkept

import (
	"fmt"
	"os"
)

var last error

//lean:trusted
func Put(e error) { last = e }

//lean:trusted
func Show() { fmt.Println(last) }

//lean:trusted
func ShowNow(e error) { fmt.Println(e) }

// Alias keeps the error under another name.
//
//lean:trusted
func Alias() error {
	_, e := os.Stat("/nope")
	err := e
	last = e
	return err
}

//lean:trusted
func Kept() error { return last }
