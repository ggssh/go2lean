package slicebase

var ticks int

func text() string  { ticks++; return "abc" }
func data() []byte  { ticks++; return []byte{3, 4, 5} }
func bound() int    { ticks = ticks*10 + 2; return 1 }
func Text() int     { ticks = 0; s := text()[1:]; return ticks + len(s) }
func Tail() int     { ticks = 0; n := len(data()[bound():]); return n + ticks }
func Read() int     { ticks = 0; b := data()[1:][0]; return int(b) + ticks }
func Explicit() int { ticks = 0; b := data()[1:2][0]; return int(b) + ticks }
func Size() int     { p := new([2]byte); return len(p[:]) }
func Nil() int      { var p *[2]byte; return len(p[:]) }
