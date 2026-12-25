// Package slicenilreject compares slices with nil where an empty slice can be
// nil or not nil (issue #928).
package slicenilreject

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
	var x []int
	for _, x = range [][]int{{}, nil} {
	}
	return x == nil
}

//lean:ensures true
func C17(a []int) bool { m := map[int][]int{}; x, ok := m[1]; return x == nil && !ok }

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
func C30(a []int) bool { s := struct{ v []int }{}; return s.v == nil }

//lean:ensures true
func C32(a []int) bool { x := [3]int{}; y := x[:0]; return y == nil }

// Param cannot say it in a contract.
//
//lean:requires a != nil
func Param(a []int) int { return len(a) }

//lean:ensures result == nil
func Unknown(a []int) []int { return a }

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

//lean:ensures true
func AppendNothing(a []int) bool {
	x := append(a)
	return x == nil
}

//lean:ensures true
func OfField(f struct{ get func() []int }) bool { return f.get() == nil }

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

// The model does not have the body of a trusted function.
//
//lean:trusted
func trusted() []int { return []int{} }

//lean:ensures true
func Trusted() bool { return trusted() == nil }
