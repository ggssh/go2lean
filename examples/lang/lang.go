// Package lang has the language constructs of go2lean issue #61: make with a
// capacity, named types that are not structs (and their methods), nil of more
// types, and type assertions and type switches on any and on error.
package lang

import "errors"

// --- make with a capacity

// Buffer makes a slice of n elements with room for c. The model has no
// capacity: it checks that 0 <= n <= c, as Go does, and then ignores c. The
// arguments are int8, so that the differential test does not ask for a slice
// that is too large for memory.
//
//lean:requires 0 <= n && n <= c
//lean:ensures len(result) == int(n)
func Buffer(n, c int8) []int {
	return make([]int, n, c)
}

// BufferAny does not need the arguments in range: Go panics if n is negative
// or c is less than n, and so does the model.
//
//lean:may_panic
//lean:ensures len(result) == int(n)
func BufferAny(n, c int8) []int {
	return make([]int, n, c)
}

// WithSeven makes a slice of n zeros with room for one more, and appends 7.
//
//lean:ensures len(result) == int(n)+1 && result[int(n)] == 7
func WithSeven(n uint8) []int {
	s := make([]int, n, int(n)+1)
	s = append(s, 7)
	return s
}

// --- named types that are not structs

// Color is a Kind of enum, with constants from iota.
type Color uint8

const (
	Red Color = iota
	Green
	Blue
)

// Name gives the name of a color.
//
//lean:ensures len(result) > 0
func (c Color) Name() string {
	switch c {
	case Red:
		return "red"
	case Green:
		return "green"
	case Blue:
		return "blue"
	}
	return "unknown"
}

// Next gives the color after c, and Red after Blue.
//
//lean:requires c <= 2
//lean:ensures result <= 2 && (c == 2 ==> result == 0) && (c < 2 ==> result == c+1)
func (c Color) Next() Color {
	if c >= Blue {
		return Red
	}
	return c + 1
}

// Cycle goes n times to the next color, from Red.
//
//lean:requires 0 <= n && n <= 3
//lean:ensures n == 0 ==> result == Red
//lean:ensures n == 1 ==> result == Green
//lean:ensures n == 3 ==> result == Red
func Cycle(n int) Color {
	c := Red
	//lean:invariant 0 <= i && i <= n
	//lean:invariant i == 0 ==> c == Red
	//lean:invariant i == 1 ==> c == Green
	//lean:invariant i == 2 ==> c == Blue
	//lean:invariant i == 3 ==> c == Red
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		c = c.Next()
	}
	return c
}

// FromInt converts an integer to a color: the conversion keeps the low 8 bits,
// as in Go.
//
//lean:ensures 0 <= int(result) && int(result) <= 255
//lean:ensures 0 <= i && i < 256 ==> int(result) == i
func FromInt(i int) Color {
	return Color(i)
}

// ToInt converts a color to an integer.
//
//lean:ensures result == int(c)
func ToInt(c Color) int {
	return int(c)
}

// Path is a string with methods.
type Path string

// IsAbs tells if the path starts with a slash.
//
//lean:ensures result == (len(p) > 0 && p[0] == 47)
func (p Path) IsAbs() bool {
	return len(p) > 0 && p[0] == '/'
}

// Join joins two paths with a slash.
//
//lean:requires len(p) < 1000 && len(q) < 1000
//lean:ensures len(result) == len(p)+1+len(q)
func (p Path) Join(q Path) Path {
	return p + "/" + q
}

// Str converts a path to a string.
func (p Path) Str() string {
	return string(p)
}

// Stack is a slice with methods. Push returns the new stack: an append
// function.
type Stack []int

// Push adds x on top.
//
//lean:requires len(s) < 1000
//lean:ensures len(result) == len(s)+1 && result[len(s)] == x
func (s Stack) Push(x int) Stack {
	return append(s, x)
}

// Len is the number of elements.
//
//lean:ensures result == len(s)
func (s Stack) Len() int {
	return len(s)
}

// Top is the element on top.
//
//lean:requires len(s) > 0
//lean:ensures result == s[len(s)-1]
func (s Stack) Top() int {
	return s[len(s)-1]
}

// PushTop pushes x and reads the top: it gives x.
//
//lean:requires len(s) < 1000
//lean:ensures result == x
func PushTop(s Stack, x int) int {
	s = s.Push(x)
	return s.Top()
}

// Counts is a map with methods.
type Counts map[string]int

// Inc adds one to the count of k. A map is a value in the model, so the
// method returns the new map and the caller takes it back.
//
//lean:requires c != nil && len(c) < 1000 && c[k] < 1000
//lean:ensures c[k] == old(c)[k]+1
func (c Counts) Inc(k string) {
	c[k]++
}

// Get is the count of k.
//
//lean:ensures result == c[k]
func (c Counts) Get(k string) int {
	return c[k]
}

// TwiceCount counts k two times.
//
//lean:ensures result == 2
func TwiceCount(k string) int {
	c := Counts{}
	c.Inc(k)
	c.Inc(k)
	return c.Get(k)
}

// Total is an integer with a method that has a pointer receiver.
type Total int

// Add adds n to the total.
//
//lean:requires t != nil && int(*t) >= 0 && int(*t) < 1000 && 0 <= n && n < 1000
//lean:ensures t != nil && int(*t) == int(*old(t)) + n
func (t *Total) Add(n int) {
	*t += Total(n)
}

// TotalDemo adds to a Total through a pointer.
//
//lean:ensures result == 7
func TotalDemo() int {
	t := new(Total)
	t.Add(3)
	t.Add(4)
	return int(*t)
}

// --- nil of more types

// Shape is an interface of the package.
type Shape interface {
	Area() int
}

// Square is a Shape.
type Square struct{ Side int }

// Area is the area of the square.
func (s Square) Area() int {
	return s.Side * s.Side
}

// NilShape is a nil interface value.
//
//lean:ensures result == nil
func NilShape() Shape {
	return nil
}

// AreaOr gives the area of s, or d if s is nil.
//
//lean:ensures s == nil ==> result == d
func AreaOr(s Shape, d int) int {
	if s == nil {
		return d
	}
	return s.Area()
}

// AreaOrSquare makes a nil Shape or a Square, and gives its area or d.
//
//lean:ensures isNil ==> result == d
func AreaOrSquare(side, d int, isNil bool) int {
	var s Shape
	if !isNil {
		s = Square{side}
	}
	return AreaOr(s, d)
}

// NilShapeIsNil is true: a nil interface value is nil.
//
//lean:ensures result
func NilShapeIsNil() bool {
	return NilShape() == nil
}

// NilSlice is a nil slice. In the model it is an empty slice.
//
//lean:ensures len(result) == 0
func NilSlice() []int {
	return nil
}

// NilMap is a nil map.
//
//lean:ensures result == nil
func NilMap() map[string]int {
	return nil
}

// NilFunc is a nil function value. A call of it panics.
func NilFunc() func(int) int {
	return nil
}

// CallNil calls a nil function: it panics, in Go and in the model.
//
//lean:may_panic
func CallNil() int {
	f := NilFunc()
	return f(1)
}

// --- any

// Pair is a struct that an any can hold.
type Pair struct{ A, B int }

// Describe gives a number for the dynamic type of x.
//
//lean:ensures x == nil ==> result == -1
func Describe(x any) int {
	switch v := x.(type) {
	case nil:
		return -1
	case int:
		return v
	case string:
		return len(v)
	case bool:
		if v {
			return 1
		}
		return 0
	case Pair:
		return v.A + v.B
	case Color:
		return int(v)
	case error:
		return 100
	case int8, int16:
		return 7
	default:
		return -2
	}
}

// IntOr gives x if it is an int, and d otherwise.
//
//lean:ensures x == nil ==> result == d
func IntOr(x any, d int) int {
	if n, ok := x.(int); ok {
		return n
	}
	return d
}

// MustInt gives x, which must be an int: it panics if it is not.
//
//lean:may_panic
//lean:ensures x != nil
func MustInt(x any) int {
	return x.(int)
}

// SumPair adds the fields of a Pair in x.
func SumPair(x any) int {
	if p, ok := x.(Pair); ok {
		return p.A + p.B
	}
	return 0
}

// Box puts an int in an any.
func Box(n int) any {
	return n
}

// Unbox puts n in an any and reads it back.
//
//lean:ensures result == n
func Unbox(n int) int {
	return IntOr(Box(n), -1)
}

// BoxKinds makes an any of each dynamic type, in a slice.
//
//lean:ensures len(result) == 6 && result[4] == nil
func BoxKinds(i int, s string, p Pair, c Color) []any {
	return []any{i, s, p, c, nil, true}
}

// Distinct tells a Color from a uint8 with the same value: they are two
// dynamic types.
//
//lean:ensures result == 0
func Distinct() int {
	var x any = Red
	if _, ok := x.(uint8); ok {
		return 1
	}
	return 0
}

// --- error

// CodeErr is an error type.
type CodeErr struct{ Code int }

// Error is the text of the error.
func (e CodeErr) Error() string {
	return "code error"
}

// ErrNone is a sentinel.
var ErrNone = errors.New("none")

// CodeOf gives the code of a CodeErr, or -1.
//
//lean:ensures err == nil ==> result == -1
func CodeOf(err error) int {
	if ce, ok := err.(CodeErr); ok {
		return ce.Code
	}
	return -1
}

// Classify uses a type switch on an error.
//
//lean:ensures err == nil ==> result == 0
func Classify(err error) int {
	switch e := err.(type) {
	case nil:
		return 0
	case CodeErr:
		return e.Code
	default:
		return -1
	}
}

// MakeErr makes an error of type CodeErr.
func MakeErr(c int) error {
	return CodeErr{c}
}

// RoundTrip makes a CodeErr an error, and reads its code back with a type
// assertion.
//
//lean:ensures result == c
func RoundTrip(c int) int {
	var err error = CodeErr{c}
	if ce, ok := err.(CodeErr); ok {
		return ce.Code
	}
	return -1
}

// AsError reads the error in x, or nil.
//
//lean:ensures x == nil ==> result == nil
func AsError(x any) error {
	if e, ok := x.(error); ok {
		return e
	}
	return nil
}

// WrapErr puts an error in an any: a nil error is a nil any.
//
//lean:ensures err == nil ==> result == nil
//lean:ensures err != nil ==> result != nil
func WrapErr(err error) any {
	return err
}

// IsError tells if x holds an error.
//
//lean:ensures x == nil ==> !result
func IsError(x any) bool {
	_, ok := x.(error)
	return ok
}

// CodeThroughAny puts a CodeErr in an any, takes it out as an error, and
// reads the code.
//
//lean:ensures result == c
func CodeThroughAny(c int) int {
	var x any = CodeErr{c}
	if e, ok := x.(error); ok {
		if ce, ok := e.(CodeErr); ok {
			return ce.Code
		}
	}
	return -1
}

// Digit is 9*(c>>6) + (c&15): the untyped constants are bytes, also next to a
// shift (issue #331).
//
//lean:ensures 0 <= int(result) && int(result) <= 255
func Digit(c byte) byte {
	return 9*(c>>6) + (c & 15)
}
