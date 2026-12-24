// Package deppanic calls the Error of its argument.
package deppanic

import (
	"errors"
	"fmt"
)

// p_dep_kept

type EPDepKept struct{ I int }

var tPDepKept = []string{"a"}

//lean:may_panic
func (e EPDepKept) Error() string { return tPDepKept[e.I] }

// p_dep_req

type EPDepReq struct{ I int }

var tPDepReq = []string{"a"}

//lean:requires e.I == 0
func (e EPDepReq) Error() string { return tPDepReq[e.I] }

// p_dep_string

func TextPDepString(e fmt.Stringer) string { return e.String() }

// p_give_wrap

func TextPGiveWrap(e error) string { return errors.Unwrap(e).Error() }

// p_give

func TextPGive(e error) string { return e.Error() }
