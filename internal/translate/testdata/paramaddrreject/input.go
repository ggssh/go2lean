// Package paramaddrreject has calls that can set a parameter through its
// address (issue #928). Go gives the caller nothing of the new value.
package paramaddrreject

type Stack []int

func (s *Stack) Push(x int) { *s = append(*s, x) }

// Twice replaces the stack through another method.
func (s *Stack) Twice(x int) {
	s.Push(x)
	(*s).Push(x)
}

// Deref has the method call on *s only.
func (s *Stack) Deref(x int) { (*s).Push(x) }

func cut(s *[]int) { *s = nil }

func through(s *[]int) { cut(s) }

//lean:trusted
func trusted(s *[]int) { (*s)[0] = 1 }

type P struct{ x int }

func point(p **P) { *p = &P{7} }

func renew(m *map[int]int) { *m = map[int]int{} }

//lean:ensures true
func Method(s Stack) { s.Push(1) }

//lean:ensures true
func AddrMethod(s Stack) { (&s).Twice(1) }

//lean:ensures true
func DerefMethod(s Stack) { s.Deref(1) }

//lean:ensures true
func Slice(s []int) { cut(&s) }

//lean:ensures true
func Through(s []int) { through(&s) }

//lean:ensures true
func Trusted(s []int) { trusted(&s) }

//lean:ensures true
func Pointer(p *P) { point(&p) }

//lean:ensures true
func Map(m map[int]int) { renew(&m) }

//lean:ensures true
func Variadic(s ...int) { cut(&s) }

//lean:ensures true
func Result(s []int) []int { cut(&s); return s }

//lean:ensures true
func Alias(s []int) { p := &s; cut(p) }

//lean:ensures true
func Deferred(s []int) { defer cut(&s) }

//lean:ensures true
func (s Stack) Receiver() { s.Push(1) }

//lean:ensures true
func Literal(s []int) int {
	f := func() { s = nil }
	f()
	return len(s)
}

type Tool struct{ n int }

func (t Tool) Clear(s *[]int, n int) { *s = nil }

func byMethod(s *[]int) { Tool{}.Clear(s, 1) }

//lean:ensures true
func ByMethod(s []int) { byMethod(&s) }

//lean:ensures true
func Argument(s []int) { Tool{}.Clear(&s, 1) }

func down(s *[]int, n int) {
	if n > 0 {
		down(s, n-1)
		return
	}
	*s = nil
}

//lean:ensures true
func Recursive(s []int) { down(&s, 3) }

func other(s *[]int) {
	p := s
	*p = nil
}

//lean:ensures true
func Renamed(s []int) { other(&s) }

type L []int

// CutN sets the slice behind p, its receiver and not its parameter n.
func (p *L) CutN(n int) { *p = (*p)[:n] }

// The receiver is an argument of a method expression: the function can
// replace the value of s. go2lean rejects each call of a method expression.
//
//lean:ensures true
func MethodExpr(s L) {
	s[0] = 1
	(*L).CutN(&s, 1)
}

func viaExpr(p *L) { (*L).CutN(p, 1) }

//lean:ensures true
func ViaExpr(s L) {
	s[0] = 1
	viaExpr(&s)
}
