// Package lastalias has errors that other code has under another name, or that a
// print gets before a write and prints after it (issue #1046). In Go each
// function can run the method of Bad.
package lastalias

import (
	"errors"
	"fmt"
	"io/fs"
	"log"
	"os"
	"path/filepath"

	"example.com/fmtcross/depkept"
)

var N int

type Bad struct{ X []int }

func (Bad) Error() string { N++; return "bad" }

//lean:trusted
func mut(err error) bool {
	var pe *fs.PathError
	if errors.As(err, &pe) {
		pe.Err = Bad{}
	}
	return true
}

//lean:trusted
func save(e error) { saved = e }

var saved error

func aliasResult() error {
	_, e := os.Stat("/nope")
	err := e
	save(e)
	return err
}

func deferMut() error {
	_, e := os.Stat("/nope")
	err := e
	defer mut(e)
	return err
}

//lean:ensures true
func Alias() {
	_, e := os.Stat("/nope")
	err := e
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func VarAlias() {
	_, e := os.Stat("/nope")
	var err error = e
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func Conversion() {
	_, e := os.Stat("/nope")
	err := error(e)
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func Paren() {
	_, e := os.Stat("/nope")
	err := (e)
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func If() {
	_, e := os.Stat("/nope")
	if err := e; mut(e) {
		fmt.Println(err)
	}
}

//lean:ensures true
func Switch() {
	_, e := os.Stat("/nope")
	switch err := e; {
	case mut(e):
		fmt.Println(err)
	}
}

//lean:ensures true
func Chain() {
	_, a := os.Stat("/nope")
	b := a
	c := b
	mut(b)
	fmt.Println(c)
}

//lean:ensures true
func Tuple() {
	_, e := os.Stat("/nope")
	n, err := 1, e
	mut(e)
	fmt.Println(n, err)
}

//lean:ensures true
func Assigned() {
	_, e := os.Stat("/nope")
	_, err := os.Stat("/nope")
	err = e
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func KeptBefore() {
	_, e := os.Stat("/nope")
	saved = e
	err := e
	mut(saved)
	fmt.Println(err)
}

//lean:ensures true
func Result() {
	err := aliasResult()
	mut(saved)
	fmt.Println(err)
}

//lean:ensures true
func DeferMut() {
	fmt.Println(deferMut())
}

//lean:ensures true
func Walk() {
	fmt.Println(filepath.Walk("/nope", func(_ string, _ fs.FileInfo, err error) error {
		e := err
		mut(err)
		return e
	}))
}

//lean:ensures true
func Defer() {
	_, err := os.Stat("/nope")
	defer fmt.Println(err)
	mut(err)
}

//lean:ensures true
func DeferPrintf() {
	_, err := os.Stat("/nope")
	defer fmt.Printf("%v\n", err)
	mut(err)
}

//lean:ensures true
func DeferLog() {
	_, err := os.Stat("/nope")
	defer log.Println(err)
	mut(err)
}

//lean:ensures true
func DeferIf() {
	if _, err := os.Stat("/nope"); err != nil {
		defer fmt.Println(err)
		mut(err)
	}
}

//lean:ensures true
func Go() {
	_, err := os.Stat("/nope")
	go fmt.Println(err)
	mut(err)
}

//lean:ensures true
func Dependency() {
	err := depkept.Alias()
	mut(depkept.Kept())
	fmt.Println(err)
}

//lean:ensures true
func Given() {
	_, err := os.Stat("/nope")
	depkept.Put(err)
	mut(err)
	depkept.Show()
}

//lean:ensures true
func DeferGiven() {
	_, err := os.Stat("/nope")
	defer depkept.ShowNow(err)
	mut(err)
}
