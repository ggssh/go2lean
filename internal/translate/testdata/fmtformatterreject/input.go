package fmtformatterreject

import (
	"fmt"
	"log"
	"strings"
)

// The reproducer of issue #642: a pointer-receiver Format on a type that is
// an error, printed with %v. Go calls Format; the model of Sprintf does not.
type Sample struct{ Msg string }

func (e *Sample) Error() string { return e.Msg }

var invoked bool

func (e *Sample) Format(s fmt.State, verb rune) { invoked = true }

//lean:ensures !result
func Show(msg string) bool {
	invoked = false
	_ = fmt.Sprintf("%v", &Sample{Msg: msg})
	return invoked
}

// Through an error interface: the pointer to Sample is an error.
//
//lean:ensures true
func ViaError(err error) string { return fmt.Sprintf("%v", err) }

// Through any.
//
//lean:ensures true
func ViaAny(x any) string { return fmt.Sprint(x) }

// A value receiver, printed as a value.
type Val struct{ N int }

func (Val) Format(s fmt.State, verb rune) { invoked = true }

//lean:ensures true
func ValueRecv(v Val) string { return fmt.Sprintf("%d", v) }

// A promoted method of an embedded type.
type Outer struct{ Val }

//lean:ensures true
func Promoted(o Outer) string { return fmt.Sprintf("%v", o) }

// A struct with an exported field of such a type, and a slice of them.
type Holder struct{ V Val }

//lean:ensures true
func InStruct(h Holder) string { return fmt.Sprintf("%v", h) }

//lean:ensures true
func InSlice(vs []Val) string { return fmt.Sprint(vs) }

// The other functions of the family.
//
//lean:ensures true
func Print(v Val) { fmt.Println(v) }

//lean:ensures true
func Fprint(v *Val) { fmt.Printf("%v\n", v) }

//lean:ensures true
func Log(v Val) { log.Printf("%v", v) }

//lean:ensures true
func Wrap(v Val) error { return fmt.Errorf("wrap: %v", v) }

// A GoString method is called for %#v.
type G struct{}

func (G) GoString() string { invoked = true; return "G" }

//lean:ensures true
func GoStr(g G) string { return fmt.Sprintf("%#v", g) }

//lean:ensures true
func ToBuilder(v Val) string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "%v", v)
	return sb.String()
}
