// Package chanok prints values that a local channel gives (issue #1047), in a
// program that has an Error and a String method that can run forever.
package chanok

import (
	"errors"
	"fmt"
	"strconv"
)

type Bad struct{ X int }

func (b Bad) Error() string {
	for b.X != 0 {
		b.X -= 2
	}
	return "bad"
}

func (b Bad) String() string { return b.Error() }

//lean:trusted
func parse(s string) error {
	errs := make(chan error, 1)
	send := func() {
		_, err := strconv.Atoi(s)
		errs <- fmt.Errorf("parse: %w", err)
	}
	send()
	err, ok := <-errs
	if !ok {
		return <-errs
	}
	return err
}

//lean:trusted
func again() error {
	var errs chan error
	errs = make(chan error, 2)
	errs <- errors.New("a")
	errs <- (<-errs)
	return <-(errs)
}

//lean:ensures true
func Print(s string) string {
	a, b := parse(s), again()
	return fmt.Sprint(a) + fmt.Sprint(b)
}
