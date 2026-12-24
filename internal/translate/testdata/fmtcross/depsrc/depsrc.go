// Package depsrc gives errors to package srcvalue.
package depsrc

import (
	"errors"
	"fmt"
	"os"
	"strings"
)

// src_depwrap

func WrapSrcDepwrap(e error) error { return e }

// src_depwrap2

func WrapSrcDepwrap2(e error) error { return e }

// src_deplocalvar

var NSrcDeplocalvar int

type badSrcDeplocalvar struct{}

func (badSrcDeplocalvar) Error() string { NSrcDeplocalvar++; return "x" }

func FSrcDeplocalvar() error { var e error = badSrcDeplocalvar{}; return e }

// src_depgen

func FSrcDepgen[T error](e T) error { return e }

// src_depiface

type GSrcDepiface interface{ Get() error }

func FSrcDepiface(g GSrcDepiface) error { return g.Get() }

// src_depcb

func FSrcDepcb(g func() error) error { return g() }

// src_depfield

type SSrcDepfield struct{ E error }

func (s SSrcDepfield) Get() error { return s.E }

// src_depouter

type OSrcDepouter struct{ E error }

func (o OSrcDepouter) Error() string { return "o" + o.E.Error() }

func FSrcDepouter(e error) error { return OSrcDepouter{e} }

// ok_dep

func FOkDep(n int) error {
	if n > 0 {
		return fmt.Errorf("n is %d", n)
	}
	return nil
}

// ok_depwrap

func FOkDepwrap() error {
	if _, err := os.Stat("/nope"); err != nil {
		return fmt.Errorf("n: %w", err)
	}
	return nil
}

// ok_p_msg

type EOkPMsg struct {
	S []string
	M string
}

func (e *EOkPMsg) Error() string { return e.M + strings.Join(e.S, ",") }

// ok_nested

type AOkNested struct{ X int }

func (a AOkNested) String() string { return "a" }

type BOkNested struct{ X int }

type TOkNested struct {
	FA AOkNested
	FB BOkNested
	L  []AOkNested
}

func (t TOkNested) String() string { return fmt.Sprintf("%v %v %v", t.FA, t.FB, t.L) }

// ok_dep_table

type COkDepTable int

const RedOkDepTable COkDepTable = 0

var namesOkDepTable = map[COkDepTable]string{RedOkDepTable: "red"}

func (c COkDepTable) String() string { return namesOkDepTable[c] }

// src_dep_var

var ErrSrcDepVar = errors.New("x")

// src_depany

type SSrcDepany struct{ V any }

func FSrcDepany(v any) any { return SSrcDepany{v} }

// src_depunwrap

var lastSrcDepunwrap error

type WSrcDepunwrap struct{}

func (WSrcDepunwrap) Error() string { return "w" }
func (WSrcDepunwrap) Unwrap() error { return lastSrcDepunwrap }

func RegSrcDepunwrap(e error)        { lastSrcDepunwrap = e }
func GetSrcDepunwrap() error         { return WSrcDepunwrap{} }
func UnwSrcDepunwrap(e error) string { return errors.Unwrap(e).Error() }
