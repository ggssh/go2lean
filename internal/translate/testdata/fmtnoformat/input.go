package fmtnoformat

import "fmt"

// No type has a Format method: fmt calls translate as before.
type Plain struct{ Msg string }

func (e *Plain) Error() string { return e.Msg }

//lean:ensures true
func Show(msg string) string {
	var err error = &Plain{Msg: msg}
	return fmt.Sprintf("%v", err)
}

// A method named Format that is not a fmt.Formatter (another signature)
// is not called by fmt.
type Other struct{}

func (Other) Format(layout string) string { return layout }

//lean:ensures true
func Basic(n int, s string) string { return fmt.Sprintf("%d %s", n, s) }
