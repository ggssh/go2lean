// Package depmadetwo uses a package that makes an error with memory, only in the
// body of a function (issue #912).
package depmadetwo

import "example.com/fmtcross/depmade"

func Has(p []string) bool { return depmade.New(p) != nil }
