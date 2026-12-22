// Package time has a type Duration (issue #841).
package time

type Duration int64

//lean:ensures result == 3
func (d Duration) Seconds() int { return 3 }

//lean:ensures result == 3
func F() int { return Duration(0).Seconds() }
