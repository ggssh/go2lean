// Package deferpkgreject has deferred calls that read package-level variables,
// or other memory before a call that writes such a variable (issue #971).
package deferpkgreject

type P struct{ x int }

func (p *P) chk() {
	if p.x == 9 {
		panic("nine")
	}
}

type G struct {
	x int
	p P
}

var g P
var h G
var gs = []P{{1}, {2}}
var arr [2]P
var ns = []int{1, 2}

func set()     { g.x = 9 }
func inc() int { g.x++; return g.x }
func seth()    { h.p.x = 9 }
func setgs()   { gs[0].x = 9 }
func setarr()  { arr[0].x = 9 }
func setns()   { ns[0] = 9 }

func F() int {
	g.x = 0
	defer g.chk()
	set()
	return 1
}

func TwoDefers() int {
	g.x = 0
	defer g.chk()
	defer set()
	return 1
}

func Nested(a bool) int {
	if a {
		defer h.p.chk()
	}
	seth()
	return 1
}

func Element() int {
	defer gs[0].chk()
	setgs()
	return 1
}

func ArrayElement() int {
	defer arr[0].chk()
	setarr()
	return 1
}

func InReturn() int {
	defer g.chk()
	return inc()
}

func InAssign() int {
	defer g.chk()
	x := inc()
	return x
}

func Paren() int {
	defer (&g).chk()
	set()
	return 1
}

func see(s []int) {
	if len(s) > 0 && s[0] == 9 {
		panic("nine")
	}
}

// The argument is the memory of the variable.
func Slice() int {
	defer see(ns)
	setns()
	return 1
}

func Part() int {
	defer see(ns[:1])
	setns()
	return 1
}

// A call that writes a package-level variable counts as each write does.
func Other(s []int) int {
	defer see(s)
	set()
	return 1
}

func Deep(s []int) int {
	defer see(s)
	return deep()
}

func deep() int { return inc() }

// Node has a value whose method takes its address: the model copies the value
// at the defer, and a call writes the node.
//
//lean:heap
type Node struct{ p P }

func setNode(n *Node) { n.p.x = 9 }

func HeapField() int {
	n := &Node{}
	defer n.p.chk()
	setNode(n)
	return 1
}

// A literal writes the variable that it captures.
func Captured() int {
	p := P{}
	f := func() { p.x = 9 }
	defer p.chk()
	f()
	return 1
}

type setter interface{ set() }

func (p *P) set() { p.x = 9 }

func Interface(s []int, i setter) int {
	defer see(s)
	i.set()
	return 1
}
