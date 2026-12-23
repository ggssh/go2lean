// Package trustedwriteok has //lean:trusted functions that get a slice, a map
// or a pointer. If the body can write it, the function gives the final value
// back, and the caller knows only what the contract says (issue #892). If each
// use only reads it, the caller knows that it is the same.
package trustedwriteok

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"reflect"
	"slices"
	"sort"
)

type P struct{ X int }

// These write.

//lean:trusted
func Closure(s []int) { func(a []int) { a[0] = 2 }(s) }

//lean:trusted
func Var(s []int) { f := func() { s[0] = 2 }; f() }

//lean:trusted
func Reflect(s []int) { reflect.ValueOf(s).Index(0).SetInt(2) }

//lean:trusted
func Swap(s []int) { reflect.Swapper(s)(0, 1) }

//lean:trusted
func Clear(m map[int]int) { clear(m) }

//lean:trusted
func Scan(p *P) { fmt.Sscan("2", &p.X) }

//lean:trusted
func Pointers(s []int) {
	for _, p := range []*int{&s[0]} {
		*p = 2
	}
}

//lean:trusted
func Helper(s []int) { helper(s)[0] = 2 }

func helper(s []int) []int { return s[:1] }

//lean:trusted
func Defer(s []int) { defer copy(s, []int{2}) }

type I interface{ Same(s []int) []int }

type T struct{ X int }

func (T) Same(s []int) []int { return s }

//lean:trusted
func Dynamic(i I, s []int) { i.Same(s)[0] = 2 }

//lean:trusted
func Inc(s []int) { helper(s)[0]++ }

//lean:trusted
func Range(s []int) {
	for helper(s)[0] = range 3 {
	}
}

//lean:trusted
func Named(s []int) { named(s)[0] = 2 }

//lean:trusted
func named(s []int) (r []int) { r = s[:1]; return }

type fill struct{ X int }

func (fill) Write(p []byte) (int, error) { p[0] = 2; return 1, nil }

//lean:trusted
func Writer(p []byte) { var w io.Writer = fill{}; w.Write(p) }

type raw []byte

func (raw) UnmarshalJSON(b []byte) error { b[0] = 2; return nil }

//lean:trusted
func Unmarshal(s []byte) { var r raw; json.Unmarshal(s, &r) }

// WriteTo gives the bytes to the Write of fill.
//
//lean:trusted
func WriteTo(s []byte) { bytes.NewReader(s).WriteTo(fill{}) }

type list []int

//lean:trusted
func (l list) MarshalText() ([]byte, error) { l[0] = 2; return nil, nil }

//lean:trusted
func Print(l list) { json.Marshal(l) }

// These read.

//lean:trusted
func Sum(b []byte) int { h := sha256.Sum256(b); return int(h[0]) }

//lean:trusted
func Text(s []int, m map[string]int) string { return fmt.Sprint(s, m, len(s), cap(s)) }

//lean:trusted
func JSON(p *P) string { b, _ := json.Marshal(p); return string(b) }

//lean:trusted
func Sorted(s []int) []int { t := slices.Clone(s); sort.Ints(t); return t }

//lean:trusted
func Save(b []byte) { _ = os.WriteFile("f", b, 0o600) }

type L interface{ Len(s []int) int }

func (T) Len(s []int) int { return len(s) }

//lean:trusted
func Length(l L, s []int) int { return l.Len(s) }

//lean:ensures true
func Run(s []int, i I) int {
	if len(s) < 2 {
		return 0
	}
	Closure(s)
	Dynamic(i, s)
	return s[0] + len(Text(s, nil)) + Length(T{1}, s)
}
