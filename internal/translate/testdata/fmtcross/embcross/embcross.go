// Package embcross: an error that embeds a nil pointer goes to a package that calls its Error.
package embcross

import (
	"example.com/fmtcross/embcallee"
)

type In struct{ S string }

func (i In) Error() string { return i.S }

//lean:trusted
func mk() error {
	type W struct{ *In }
	return W{}
}

//lean:ensures result == 1
func Run() int { return embcallee.Text(mk()) }
