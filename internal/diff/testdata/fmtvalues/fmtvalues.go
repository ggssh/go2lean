// Package fmtvalues exercises the exact subset of fmt's text operations.
package fmtvalues

import "fmt"

//lean:ensures true
func Formatted(s string, i int64, u uint64, b bool) string {
	return fmt.Sprintf("%%:%s:%d:%d:%t:%v:%v:%v:%v", s, i, u, b, s, i, u, b)
}

//lean:ensures true
func Unformatted(s string, i int64, u uint64, b bool) string {
	// Adjacent non-strings get a space. Even an empty string breaks the pair.
	return fmt.Sprint(i, u, "", b, s, i, b)
}

//lean:ensures true
func Empty() string {
	return fmt.Sprint() + fmt.Sprintf("%%")
}

//lean:ensures true
func Boundaries() string {
	return fmt.Sprintf("\xff%d%%\x00%d", int64(-1<<63), uint64(1<<64-1)) + fmt.Sprint("\xff", false)
}
