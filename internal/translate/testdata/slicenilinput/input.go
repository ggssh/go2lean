// Package slicenilinput compares slices with nil where an empty slice can be
// nil or not nil (issues #928 and #948): the comparison is an input
// (Std.sliceIsNil), and not a fact about the length.
package slicenilinput

type Stack []int

func (s *Stack) Push(x int) { *s = append(*s, x) }

func pos(a []int) []int {
	var out []int
	for _, x := range a {
		if x > 0 {
			out = append(out, x)
		}
	}
	return out
}

//lean:ensures true
func C09(a []int) bool { x := pos(a); x = x[:0]; return x == nil }

//lean:ensures true
func C10(a []int) bool { return a == nil }

//lean:ensures true
func C11(a []int) bool {
	var x []int
	if len(a) > 1 {
		x = []int{}
	}
	return x == nil
}

//lean:ensures true
func C15(a []int) bool { var s Stack; s.Push(1); return s == nil }

//lean:ensures true
func C16(a []int) bool {
	for _, x := range [][]int{{}, nil} {
		if x == nil {
			return true
		}
	}
	return false
}

//lean:ensures true
func C18(a []int) bool { x := []byte(""); return x == nil }

//lean:ensures true
func C20(a []int) bool { var x []int; f := func() { x = []int{} }; f(); return x == nil }

func bad(a []int) []int {
	if len(a) > 0 {
		return a[:0]
	}
	return nil
}

//lean:ensures true
func C23(a []int) bool { return bad(a) == nil }

func named(a []int) (r []int, ok bool) {
	if len(a) > 0 {
		r = []int{}
		return
	}
	return nil, true
}

//lean:ensures true
func C27(a []int) bool { r, _ := named(a); return r == nil }

//lean:ensures true
func C29(a []int) bool { x := []int{}; p := &x; *p = nil; return x == nil }

//lean:ensures true
func C30(a []int) bool { s := Task{}; return s.Ports == nil }

//lean:ensures true
func C32(a []int) bool { x := [3]int{}; y := x[:0]; return y == nil }

// afterLit returns another empty slice after a function literal.
func afterLit(a []int) []int {
	one := func() int { return 1 }
	if len(a) > one() {
		return nil
	}
	return []int{}
}

//lean:ensures true
func AfterLit(a []int) bool { return afterLit(a) == nil }

//lean:ensures true
func CalledInPlace() bool { return func() []int { return []int{} }() == nil }

type getter struct{ get func() []int }

//lean:ensures true
func OfField(f getter) bool { return f.get() == nil }

// A return with no values gives nil, also for a result with the name _.
func blank(b bool) (_ []int, ok bool) {
	if b {
		return
	}
	return []int{}, true
}

//lean:ensures true
func Blank() bool { r, _ := blank(true); return r == nil }

func one(b bool) (_ []int) {
	if b {
		return
	}
	return make([]int, 0)
}

//lean:ensures true
func One() int {
	if one(true) != nil {
		return 7
	}
	return 0
}

// A named result starts as nil: zeroResult(false) is nil, and zeroResult(true) is not.
func zeroResult(b bool) (r []int) {
	if b {
		r = []int{}
	}
	return
}

//lean:ensures true
func Named(b bool) bool { return zeroResult(b) == nil }

// The conversion of nil is nil.
//
//lean:ensures true
func Conversion(b bool) bool {
	x := []int(nil)
	if b {
		x = []int{}
	}
	return x == nil
}

type Port struct{ Host int }

type Task struct {
	Name  string
	Ports []Port
}

type Node struct{ Task Task }

// A field, as in kit internal/run.go.
//
//lean:ensures len(t.Ports) > 0 ==> result == "starting"
//lean:ensures result == "starting" || result == "running"
func Phase(t Task) string {
	if t.Ports != nil {
		return "starting"
	}
	return "running"
}

// The right side of && is in a branch of its own.
//
//lean:requires n != nil
//lean:ensures result == 0 ==> len(n.Task.Ports) == 0 || p != "running"
func Count(p string, n *Node) int {
	c := 0
	if (p == "running" || p == "stalled") && n.Task.Ports != nil {
		c = 1
	}
	return c
}

// Two comparisons are two inputs.
//
//lean:ensures true
func Twice(a []int) bool { return (nil == a) == (a == nil) }

//lean:ensures result ==> len(a) > 0
func Reversed(a []int) bool { return nil != a && len(a) > 0 }

// The condition of a loop: the invariant does not have it.
//
//lean:ensures true
func Loop(a []int) int {
	n := 0
	//lean:invariant n >= 0
	//lean:decreases 3 - n
	for n < 3 && a != nil {
		n++
	}
	return n
}

// A case of a switch.
//
//lean:ensures result == 1 ==> len(a) == 0
func Sw(a []int, b bool) int {
	switch {
	case b:
		return 2
	case a == nil:
		return 1
	}
	return 0
}

// A caller of an input runs in GoIO too.
//
//lean:ensures result == 5 || result == 7
func Calls(t Task) int {
	if Phase(t) == "starting" {
		return 5
	}
	return 7
}
