package fmtexactrequires

import "fmt"

type Bad struct{ Msg string }

// Error has a precondition: the exact text models are not used (issue #657).
//
//lean:requires len(e.Msg) > 0
func (e Bad) Error() string { return e.Msg }

func Plain(err error) string { return fmt.Sprintf("%v", err) }
