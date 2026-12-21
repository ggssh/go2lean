// The reproducer of issue #667 and its two siblings: a value whose String or
// Error writes a variable of this package, given to a function of package a
// that prints it.
package show

import "example.com/fmtcross/a"

var Count int

type W struct{ X int }

func (W) String() string { Count++; return "w" }

type E struct{ X int }

func (*E) Error() string { Count++; return "e" }

//lean:requires Count == 0
//lean:ensures result == 0
func Run() int { a.Show(W{}); return Count }

//lean:requires Count == 0
//lean:ensures result == 0
func RunAny() int { a.ShowAny(W{}); return Count }

//lean:requires Count == 0
//lean:ensures result == 0
func RunErr() int { a.ShowErr(&E{}); return Count }
