package fmtpurerecursive

import (
	"fmt"
	"io"
	"strings"
)

// The String and Error methods below can call themselves again, through fmt
// or directly, or loop forever. In Go that never returns (a stack overflow
// is a fatal error, which fmt does not recover), and the model of the print
// call does not run the method, so each print is rejected (issue #769).

func show[T any](x T) { fmt.Println(x) }

// U1 of issue #769: fmt.Sprintf("%v", c) calls c.String() again.
type Cents int64

func (c Cents) String() string { return fmt.Sprintf("%v", c) }

//lean:ensures result == 4
func RecRun(c Cents) int {
	show(c)
	return 4
}

// The other print functions.
type Sp int

func (s Sp) String() string { return fmt.Sprint(s) }

//lean:ensures true
func PrintSp(s Sp) { fmt.Println(s) }

type Sl int

func (s Sl) String() string { return fmt.Sprintln("x", s) }

//lean:ensures true
func PrintSl(s Sl) { fmt.Println(s) }

type Ef struct{ N int }

func (e Ef) Error() string {
	err := fmt.Errorf("e: %w", e)
	if err == nil {
		return ""
	}
	return "e"
}

//lean:ensures true
func PrintEf(e Ef) { fmt.Println(e) }

type Fp int

func (f Fp) String() string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "%v", f)
	return sb.String()
}

//lean:ensures true
func PrintFp(f Fp) { fmt.Println(f) }

// Mutual recursion: A.String prints a B, whose String prints an A.
type A int
type B int

func (a A) String() string { return fmt.Sprintf("a%v", B(a)) }
func (b B) String() string { return fmt.Sprintf("b%v", A(b)) }

//lean:ensures true
func Mutual(a A) { fmt.Println(a) }

// Through a field of the receiver (a list can be a cycle).
type Node struct {
	V    int
	Next *Node
}

func (n *Node) String() string { return fmt.Sprintf("%d %v", n.V, n.Next) }

//lean:ensures true
func Field(n *Node) { fmt.Println(n) }

// Through the elements of a slice, a map and an array.
type Tree struct{ Kids []Tree }

func (t Tree) String() string { return fmt.Sprint(t.Kids) }

//lean:ensures true
func PrintTree(t Tree) { fmt.Println(t) }

type M struct{ Sub map[string]M }

func (m M) String() string { return fmt.Sprint(m.Sub) }

//lean:ensures true
func PrintM(m M) { fmt.Println(m) }

type Arr struct{ X [1]*Arr }

func (a Arr) String() string { return fmt.Sprint(a.X) }

//lean:ensures true
func PrintArr(a Arr) { fmt.Println(a) }

// Through %v of a struct that holds the receiver type.
type In int
type Out struct{ I In }

func (i In) String() string { return fmt.Sprintf("%v", Out{I: i}) }

//lean:ensures true
func Holder(i In) { fmt.Println(i) }

// Direct recursion, and recursion of a helper.
type Rec int

func (r Rec) String() string { return r.String() }

//lean:ensures true
func PrintRec(r Rec) { fmt.Println(r) }

type Depth int

func digits(n int) string {
	if n < 10 {
		return "d"
	}
	return digits(n/10) + "d"
}

func (d Depth) String() string { return digits(int(d)) }

//lean:ensures true
func PrintDepth(d Depth) { fmt.Println(d) }

// Loops that need not end.
type Forever int

func (f Forever) String() string {
	for {
	}
}

//lean:ensures true
func PrintForever(f Forever) { fmt.Println(f) }

type While int

func (w While) String() string {
	for w > 0 {
	}
	return "w"
}

//lean:ensures true
func PrintWhile(w While) { fmt.Println(w) }

type Back int

func (b Back) String() string {
	n := 0
	for i := 0; i < 3; i++ {
		i--
		n++
	}
	return fmt.Sprint(n)
}

//lean:ensures true
func PrintBack(b Back) { fmt.Println(b) }

type Up int

func (u Up) String() string {
	s := ""
	for i := 0; i <= int(u); i++ {
		s += "u"
	}
	return s
}

//lean:ensures true
func PrintUp(u Up) { fmt.Println(u) }

type Grow int

func (g Grow) String() string {
	s := ""
	n := int(g)
	for i := 0; i < n; i++ {
		n++
		s += "g"
	}
	return s
}

//lean:ensures true
func PrintGrow(g Grow) { fmt.Println(g) }

// The bound reads a builder that the body writes through a method or &.
type GrowB int

func (g GrowB) String() string {
	var sb strings.Builder
	sb.WriteString("x")
	for i := 0; i < sb.Len(); i++ {
		sb.WriteString("y")
	}
	return sb.String()
}

//lean:ensures true
func PrintGrowB(g GrowB) { fmt.Println(g) }

type GrowF int

func (g GrowF) String() string {
	var sb strings.Builder
	sb.WriteString("x")
	for i := 0; i < len(sb.String()); i++ {
		fmt.Fprintf(&sb, "%d", i)
	}
	return sb.String()
}

//lean:ensures true
func PrintGrowF(g GrowF) { fmt.Println(g) }

// The body writes the builder of the bound through an alias: &sb is only
// pure as the writer of fmt.Fprint*.
type AliasP int

func (a AliasP) String() string {
	var sb strings.Builder
	sb.WriteString("x")
	p := &sb
	var w io.Writer = p
	for i := 0; i < sb.Len(); i++ {
		w.Write([]byte("y"))
	}
	return sb.String()
}

//lean:ensures true
func PrintAliasP(a AliasP) { fmt.Println(a) }

type AliasS int

func (a AliasS) String() string {
	var sb strings.Builder
	sb.WriteString("x")
	ws := []io.Writer{&sb}
	for i := 0; i < sb.Len(); i++ {
		ws[0].Write([]byte("y"))
	}
	return sb.String()
}

//lean:ensures true
func PrintAliasS(a AliasS) { fmt.Println(a) }

type AliasA int

func (a AliasA) String() string {
	var sb strings.Builder
	sb.WriteString("x")
	var x any = &sb
	for i := 0; i < sb.Len(); i++ {
		x.(io.Writer).Write([]byte("y"))
	}
	return sb.String()
}

//lean:ensures true
func PrintAliasA(a AliasA) { fmt.Println(a) }

// The bound reads a builder in an interface that the body writes through
// another name: the bound may read only variables of plain value types.
type AliasI int

func (a AliasI) String() string {
	var x io.Writer = &strings.Builder{}
	y := x
	x.Write([]byte("x"))
	for i := 0; i < y.(interface{ Len() int }).Len(); i++ {
		x.Write([]byte("y"))
	}
	return "a"
}

//lean:ensures true
func PrintAliasI(a AliasI) { fmt.Println(a) }

type AliasN int

func (a AliasN) String() string {
	var x io.Writer = new(strings.Builder)
	y := x
	x.Write([]byte("x"))
	for i := 0; i < y.(interface{ Len() int }).Len(); i++ {
		x.Write([]byte("y"))
	}
	return "a"
}

//lean:ensures true
func PrintAliasN(a AliasN) { fmt.Println(a) }

// The bound reads a struct or a slice that holds the builder, which the body
// writes through another name.
type AliasT int

func (a AliasT) String() string {
	s := struct{ W io.Writer }{W: &strings.Builder{}}
	w := s.W
	w.Write([]byte("x"))
	for i := 0; i < s.W.(interface{ Len() int }).Len(); i++ {
		w.Write([]byte("y"))
	}
	return "a"
}

//lean:ensures true
func PrintAliasT(a AliasT) { fmt.Println(a) }

type AliasW int

func (a AliasW) String() string {
	s := []io.Writer{&strings.Builder{}}
	w := s[0]
	w.Write([]byte("x"))
	for i := 0; i < s[0].(interface{ Len() int }).Len(); i++ {
		w.Write([]byte("y"))
	}
	return "a"
}

//lean:ensures true
func PrintAliasW(a AliasW) { fmt.Println(a) }

// A map and a slice share memory with a copy: a write of an element through
// the copy is not pure (as everywhere in a pure method).
type AliasM int

func (a AliasM) String() string {
	m := map[string]int{"k": 1}
	m2 := m
	for i := 0; i < m["k"]; i++ {
		m2["k"]++
	}
	return "m"
}

//lean:ensures true
func PrintAliasM(a AliasM) { fmt.Println(a) }

type AliasL int

func (a AliasL) String() string {
	s := [][]int{{1}, {}}
	s2 := s
	for i := 0; i < len(s[0]); i++ {
		s2[0] = []int{1, 2, 3, 4, i}
	}
	return "l"
}

//lean:ensures true
func PrintAliasL(a AliasL) { fmt.Println(a) }

// A bound that reads a pointer: rejected, though a pure method cannot
// write through it (the rule does not look further).
type PtrB struct{ Items []int }

func (p *PtrB) String() string {
	n := 0
	for i := 0; i < len(p.Items); i++ {
		n++
	}
	return fmt.Sprint(n)
}

//lean:ensures true
func PrintPtrB(p *PtrB) { fmt.Println(p) }

// The bound reads i.
type Chase int

func (c Chase) String() string {
	n := 0
	for i := 0; i < i+1; i++ {
		n++
	}
	return fmt.Sprint(n)
}

//lean:ensures true
func PrintChase(c Chase) { fmt.Println(c) }

type Jump int

func (j Jump) String() string {
again:
	if j > 0 {
		goto again
	}
	return "j"
}

//lean:ensures true
func PrintJump(j Jump) { fmt.Println(j) }

// A range over a function calls it.
type Seq struct{ S func(func(int) bool) }

func (s Seq) String() string {
	n := 0
	for range s.S {
		n++
	}
	return fmt.Sprint(n)
}

//lean:ensures true
func Ranges(s Seq) { fmt.Println(s) }
