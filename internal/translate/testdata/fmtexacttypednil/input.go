package fmtexacttypednil

import "fmt"

type PtrError struct{ Msg string }

//lean:requires e != nil
func (e *PtrError) Error() string { return e.Msg }

//lean:ensures true
func Plain() string {
	var e *PtrError
	return fmt.Sprintf("%v", e)
}

//lean:ensures true
func Quoted(key string) string {
	var e *PtrError
	return fmt.Sprintf("key %q: %v", key, e)
}
