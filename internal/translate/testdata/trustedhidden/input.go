// Package trustedhidden has //lean:trusted functions that read something of a
// slice that the model does not have (issue #988): whether an empty slice is
// nil, and the capacity. Two arguments that are equal in the model can differ
// in it, so these functions run in GoIO. The ones after Length do not read it,
// and run in GoM.
package trustedhidden

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"
	"text/template"
)

type T struct {
	Name string
	Xs   []int
}

type P struct {
	Name string
	N    int
}

//lean:trusted
//lean:ensures true
func IsNil(s []int) bool { return s == nil }

// IsNil(nil) is true, and IsNil([]int{}) is false.
//
//lean:ensures true
func Same() bool { return IsNil(nil) == IsNil([]int{}) }

//lean:trusted
func Reversed(t T) bool { return nil != t.Xs }

//lean:trusted
func Cap(s []int) int { return cap(s) }

//lean:trusted
func Mixed(b bool) int {
	x := []int{}
	if b {
		x = nil
	}
	return len(x) + map[bool]int{true: 1}[x == nil]
}

//lean:trusted
func Marshal(t T) string { b, _ := json.Marshal(t); return string(b) }

//lean:trusted
func Encode(t []string) string {
	var sb strings.Builder
	_ = json.NewEncoder(&sb).Encode(t)
	return sb.String()
}

//lean:trusted
func Nested(s [][]int) string { x := [][]int{s[0]}; b, _ := json.Marshal(x); return string(b) }

//lean:trusted
func Value(s []string) string { f := json.Marshal; b, _ := f(s); return string(b) }

//lean:trusted
func Sharp(s []int) string { return fmt.Sprintf("%d %#v", 1, s) }

//lean:trusted
func Format(f string, s []int) string { return fmt.Sprintf(f, s) }

//lean:trusted
func Deep(a, b T) bool { return reflect.DeepEqual(a, b) }

//lean:trusted
func Template(s []int) string {
	var sb strings.Builder
	_ = template.Must(template.New("").Parse(`{{printf "%#v" .}}`)).Execute(&sb, s)
	return sb.String()
}

//lean:trusted
func MarshalAny(x any) string { b, _ := json.Marshal(x); return string(b) }

//lean:trusted
func Length(s []int) int { return len(s) }

//lean:trusted
func Local(s []int) int {
	var out []int
	for _, x := range s {
		if x > 0 {
			out = append(out, x)
		}
	}
	if out == nil {
		return 0
	}
	return len(out)
}

//lean:trusted
func MarshalPlain(p P) string { b, _ := json.Marshal(p); return string(b) }

//lean:trusted
func MarshalNew(p P) string { b, _ := json.Marshal([]P{p}); return string(b) }

//lean:trusted
func Plain(name string, s []int) string { return fmt.Sprintf("%s %v", name, s) }

//lean:trusted
func SharpInt(n int) string { return fmt.Sprintf("%#x", n) }

//lean:trusted
func Kind(t T) string { return reflect.TypeOf(t).Name() }

//lean:trusted
func Pointer(p *P) bool { return p == nil }

//lean:ensures true
func Bools(s []int, t T, p P) bool {
	return Reversed(t) || Deep(t, t) || Pointer(&p) || Mixed(true) > 1
}

//lean:ensures true
func Texts(s []int, t T, xs [][]int, p P) string {
	return Marshal(t) + MarshalAny(1) + Nested(xs) + Sharp(s) + Format("%v", s) + MarshalPlain(p) + MarshalNew(p) + Plain("a", s) + SharpInt(1) + Kind(t)
}

//lean:ensures true
func Writers(ss []string, s []int) string {
	a := Encode(ss)
	b := Value(ss)
	c := Template(s)
	return a + b + c
}

//lean:ensures true
func Ints(s []int) int { return min(Cap(s), Length(s), Local(s)) }

// Quiet reads and writes through reflect what is the same for each empty slice.
//
//lean:trusted
func Quiet(t [][]int) int { return reflect.ValueOf(t).Index(0).Len() }

// Dropped uses no result of Marshal.
//
//lean:trusted
func Dropped(t T) int { json.Marshal(t); return len(t.Xs) }

// IsNilOf shows it at the end of the chain.
//
//lean:trusted
func IsNilOf(t [][]int) bool { return reflect.ValueOf(t).Index(0).IsNil() }

// Kept gives the value to a variable, which go2lean does not follow.
//
//lean:trusted
func Kept(t [][]int) bool { v := reflect.ValueOf(t).Index(0); return v.IsNil() }

// Interface gives the slice back.
//
//lean:trusted
func Interface(t [][]int) string { return fmt.Sprint(reflect.ValueOf(t).Index(0).Interface() == nil) }
