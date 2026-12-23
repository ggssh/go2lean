// Package trustedmem has //lean:trusted functions that write the memory of a
// slice through a value that does not look like the slice: an error, an
// interface of the standard library, an iterator, a panic, an address. Each one
// gives the final value back, so the caller knows only what the contract says
// (issue #892). The last functions only read.
package trustedmem

import (
	"bytes"
	"container/list"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"os/exec"
	"reflect"
	"slices"
	"sort"
	"sync"
	"unsafe"
)

type my []int

func (m my) Error() string { return "" }
func (m my) Do()           { m[0] = 2 }

// These write.

//lean:trusted
func Err(s []int) { var e error = my(s); e.(my)[0] = 2 }

//lean:trusted
func Wrapped(s []int) { e := fmt.Errorf("%w", my(s)); errors.Unwrap(e).(my)[0] = 2 }

//lean:trusted
func Joined(s []int) {
	e := errors.Join(my(s))
	e.(interface{ Unwrap() []error }).Unwrap()[0].(my)[0] = 2
}

//lean:trusted
func Launder(s []int) { writeErr(my(s)) }

//lean:trusted
func writeErr(e error) { e.(my)[0] = 2 }

//lean:trusted
func Launder2(s []int) { same(my(s)).(my)[0] = 2 }

//lean:trusted
func same(e error) error { return e }

type box struct{ e error }

//lean:trusted
func Boxed(s []int) { writeBox(box{my(s)}) }

//lean:trusted
func writeBox(b box) { b.e.(my)[0] = 2 }

//lean:trusted
func Std(s []int) { var x sort.Interface = sort.IntSlice(s); x.Swap(0, 1) }

//lean:trusted
func StdField(s []int) { x := struct{ sort.Interface }{sort.IntSlice(s)}; x.Swap(0, 1) }

//lean:trusted
func Buffer(s []byte) { var w io.Writer = bytes.NewBuffer(s[:0]); io.WriteString(w, "a") }

//lean:trusted
func Print(s []byte) { fmt.Fprint(bytes.NewBuffer(s[:0]), "a") }

//lean:trusted
func Lines(s []byte) {
	for p := range bytes.Lines(s) {
		p[0] = 2
	}
}

//lean:trusted
func Chunks(s []int) {
	for p := range slices.Chunk(s, 1) {
		p[0] = 2
	}
}

//lean:trusted
func Panic(s []int) { defer func() { recover().([]int)[0] = 2 }(); panic(s) }

//lean:trusted
func Address(s []int) { *(*int)(unsafe.Pointer(uintptr(unsafe.Pointer(&s[0])) + 0)) = 2 }

//lean:trusted
func Number(s []int) {
	n := int(uintptr(unsafe.Pointer(&s[0])))
	*(*int)(unsafe.Pointer(uintptr(n))) = 2
}

//lean:trusted
func Map(s []int) { var m sync.Map; m.Store(1, s); v, _ := m.Load(1); v.([]int)[0] = 2 }

//lean:trusted
func List(s []int) { l := list.New(); l.PushBack(s); l.Front().Value.([]int)[0] = 2 }

//lean:trusted
func Switch(s []int) {
	switch q := any(s).(type) {
	case []int:
		q[0] = 2
	}
}

//lean:trusted
func Method(s []int) { f := my(s).Do; f() }

//lean:trusted
func Writer(s []byte) { var w io.Writer = bytes.NewBuffer(s[:0]); w.Write([]byte{2}) }

//lean:trusted
func Sort(s []int) { sort.Ints(my(s)) }

//lean:trusted
func Into(b []byte, p *int) { json.Unmarshal(b, p) }

// Shared gives a slice with the same memory back.
//
//lean:trusted
func Shared(s []int) []int { return reflect.ValueOf(s).Interface().([]int) }

// These read.

//lean:trusted
func Mac(k, b []byte) []byte { h := hmac.New(sha256.New, k); h.Write(b); return h.Sum(nil) }

//lean:trusted
func Post(b []byte) error { _, err := http.Post("a", "b", bytes.NewReader(b)); return err }

//lean:trusted
func Decode(b []byte) int { n := 0; json.Unmarshal(b, &n); return n }

//lean:trusted
func Command(s []string) error { return exec.Command(s[0], s[1:]...).Run() }

//lean:trusted
func Log(s []int) { slog.Info("a", "b", s) }

//lean:trusted
func Kind(x any) string { return reflect.ValueOf(x).Kind().String() }

//lean:trusted
func Size[T any](x T) int { return int(unsafe.Sizeof(x)) }

//lean:trusted
func Say(w io.Writer, e error) { fmt.Fprintln(w, e.Error()); w.Write(nil) }

//lean:ensures true
func Run(s []int, b []byte) int {
	Err(s)
	Lines(b)
	Log(s)
	return Decode(b) + len(s)
}
