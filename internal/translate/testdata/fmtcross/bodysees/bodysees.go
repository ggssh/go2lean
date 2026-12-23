// Package bodysees gives a value to package depbody, whose fmt guard sees the
// types of depin, as its bodies use them (issue #845): it is accepted.
package bodysees

import "example.com/fmtcross/depbody"

//lean:ensures result == 1
func Run(v any) int { return depbody.Keep(v) }
