// Package lastbad prints errors that can have a Bad inside (issue #1046). Each
// function has the name of its case, and the Error of Bad runs in each of them:
// (not Executable on Linux, and not WalkFunc: these only can).
package lastbad

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"

	"example.com/fmtcross/deplast"
)

var N int

type Bad struct{ X int }

func (Bad) Error() string { N++; return "bad" }

//lean:trusted
func mut(err error) bool {
	var pe *fs.PathError
	if errors.As(err, &pe) {
		pe.Err = Bad{1}
	}
	return true
}

// Target has a method Is that writes the target.
type Target struct{ X int }

func (Target) Error() string { return "target" }

//lean:trusted
func (Target) Is(target error) bool { return mut(target) && false }

//lean:ensures true
func Call() {
	_, err := os.Stat("/nope")
	mut(err)
	fmt.Println(err)
}

//lean:ensures true
func Cond() {
	_, err := os.Stat("/nope")
	if err != nil && mut(err) {
		fmt.Println(err)
	}
}

//lean:ensures true
func Tag() {
	_, err := os.Stat("/nope")
	switch mut(err) {
	case true:
		fmt.Println(err)
	}
}

//lean:ensures true
func CaseList() {
	_, err := os.Stat("/nope")
	switch {
	case mut(err):
		fmt.Println(err)
	}
}

//lean:ensures true
func TypeSwitch() {
	_, err := os.Stat("/nope")
	switch e := err.(type) {
	case *fs.PathError:
		mut(e)
		fmt.Println(err)
	}
}

//lean:ensures true
func SameStatement() {
	_, err := os.Stat("/nope")
	fmt.Println(mut(err), err)
}

//lean:ensures true
func As() {
	_, err := os.Stat("/nope")
	var pe *fs.PathError
	if errors.As(err, &pe) {
		mut(pe)
	}
	fmt.Println(err)
}

//lean:ensures true
func IsTarget() {
	_, err := os.Stat("/nope")
	_ = errors.Is(Target{1}, err)
	fmt.Println(err)
}

//lean:ensures true
func Alias() {
	_, err := os.Stat("/nope")
	e := err
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func Wrapped() {
	_, err := os.Stat("/nope")
	e := fmt.Errorf("a: %w", err)
	mut(e)
	fmt.Println(err)
}

//lean:ensures true
func MethodValue() {
	_, err := os.Stat("/nope")
	f := err.Error
	mut(err)
	_ = f
	fmt.Println(err)
}

//lean:ensures true
func Closure() {
	_, err := os.Stat("/nope")
	set := func() { err = Bad{1} }
	set()
	fmt.Println(err)
}

//lean:ensures true
func ClosureReads() {
	_, err := os.Stat("/nope")
	f := func() { mut(err) }
	f()
	fmt.Println(err)
}

//lean:ensures true
func InClosure() {
	var err error
	f := func() {
		_, err = os.Stat("/nope")
		func() { mut(err) }()
		fmt.Println(err)
	}
	f()
}

//lean:ensures true
func OfOuter() {
	_, err := os.Stat("/nope")
	mut(err)
	func() { fmt.Println(err) }()
}

//lean:ensures true
func Address() {
	_, err := os.Stat("/nope")
	p := &err
	*p = Bad{1}
	fmt.Println(err)
}

//lean:ensures true
func Loop() {
	_, err := os.Stat("/nope")
	for i := 0; i < 2; i++ {
		fmt.Println(err)
		err = Bad{1}
	}
}

//lean:ensures true
func LoopMut() {
	_, err := os.Stat("/nope")
	for i := 0; i < 2; i++ {
		fmt.Println(err)
		mut(err)
	}
}

//lean:ensures true
func Post() {
	_, err := os.Stat("/nope")
	for i := 0; i < 2; err = (Bad{1}) {
		fmt.Println(err)
		i++
	}
}

//lean:ensures true
func Range() {
	_, err := os.Stat("/nope")
	for range 2 {
		fmt.Println(err)
		err = Bad{1}
	}
}

//lean:ensures true
func Goto() {
	i := 0
	_, err := os.Stat("/nope")
again:
	fmt.Println(err)
	err = Bad{1}
	i++
	if i < 2 {
		goto again
	}
}

//lean:ensures true
func Fallthrough(n int) {
	_, err := os.Stat("/nope")
	switch n {
	case 0:
		err = Bad{1}
		fallthrough
	case 1:
		fmt.Println(err)
	}
}

//lean:ensures true
func Branch(n int) {
	_, err := os.Stat("/nope")
	if n == 0 {
		err = Bad{1}
	}
	fmt.Println(err)
}

//lean:ensures true
func Last() {
	_, err := os.Stat("/nope")
	fmt.Println(err != nil)
	err = Bad{1}
	fmt.Println(err)
}

//lean:ensures true
func InitIsLast() {
	_, err := os.Stat("/nope")
	if err = error(Bad{1}); err != nil {
		fmt.Println(err)
	}
}

//lean:ensures true
func Param(err error, n int) {
	if n > 0 {
		_, err = os.Stat("/nope")
	}
	fmt.Println(err)
}

func two() (error, error) {
	_, err := os.Stat("/nope")
	return err, err
}

//lean:ensures true
func TwoResults() {
	a, b := two()
	mut(b)
	fmt.Println(a)
}

func twoWrap() (error, error) {
	_, err := os.Stat("/nope")
	return fmt.Errorf("a: %w", err), err
}

//lean:ensures true
func TwoResultsWrap() {
	a, b := twoWrap()
	mut(a)
	fmt.Println(b)
}

func named() (err error) {
	defer func() { mut(err) }()
	_, err = os.Stat("/nope")
	return err
}

//lean:ensures true
func NamedDefer() { fmt.Println(named()) }

//lean:ensures true
func Kept() {
	err := deplast.Keep("/nope")
	mut(deplast.Last())
	fmt.Println(err)
}

//lean:ensures true
func KeptInResult() {
	if err := deplast.Keep("/nope"); mut(deplast.Last()) {
		fmt.Println(err)
	}
}

//lean:ensures true
func Walk() {
	fmt.Println(filepath.Walk("/nope", func(_ string, _ fs.FileInfo, err error) error { return Bad{1} }))
}

//lean:ensures true
func WalkMut() {
	fmt.Println(filepath.Walk("/nope", func(_ string, _ fs.FileInfo, err error) error {
		mut(err)
		return err
	}))
}

//lean:ensures true
func WalkAssign() {
	fmt.Println(filepath.Walk("/nope", func(_ string, _ fs.FileInfo, err error) error {
		if err != nil {
			err = Bad{1}
		}
		return err
	}))
}

//lean:ensures true
func WalkOuter() {
	var last error
	err := filepath.Walk("/nope", func(_ string, _ fs.FileInfo, err error) error {
		last = err
		return err
	})
	mut(last)
	fmt.Println(err)
}

//lean:ensures true
func WalkNamed() {
	fmt.Println(filepath.Walk("/nope", func(_ string, _ fs.FileInfo, _ error) (err error) {
		defer func() { err = Bad{1} }()
		return nil
	}))
}

func walkBad(string, fs.FileInfo, error) error { return Bad{1} }

//lean:ensures true
func WalkFunc() { fmt.Println(filepath.Walk("/nope", walkBad)) }

// Executable can give the error of an earlier call on some systems.
//
//lean:ensures true
func Executable() {
	_, err := os.Executable()
	fmt.Println(err)
}

func twice(n int) error {
	_, err := os.Stat("/nope")
	if n > 0 {
		return err
	}
	mut(err)
	return err
}

//lean:ensures true
func PrivateThenNot() { fmt.Println(twice(0)) }

func stat() error {
	_, err := os.Stat("/nope")
	return err
}

func pick(n int) error {
	if n > 0 {
		return stat()
	}
	err := stat()
	mut(err)
	return err
}

//lean:ensures true
func CallThenNot() { fmt.Println(pick(0)) }
