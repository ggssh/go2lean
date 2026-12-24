// Package trustedinput has //lean:trusted functions that read something that
// is not in their arguments (issue #897): they run in GoIO, where a proof
// cannot equate two calls. The ones after Same give the same result for the
// same arguments, and run in GoM.
package trustedinput

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"maps"
	"math/rand"
	"os"
	"os/exec"
	"reflect"
	"regexp"
	"runtime"
	"slices"
	"sort"
	"strings"
	"time"
	"unsafe"
)

//lean:trusted
func Rand() int { return rand.Int() }

//lean:trusted
func Closure() int { return func() int { return time.Now().Nanosecond() }() }

//lean:trusted
func Value() int { f := rand.Int; return f() }

//lean:trusted
func Helper() int { return Rand() + 1 }

//lean:trusted
func Out(p *int) { *p = rand.Int() }

//lean:trusted
func Exec() string { b, _ := exec.Command("date").Output(); return string(b) }

//lean:trusted
func Stdin() string { var s string; fmt.Scan(&s); return s }

//lean:trusted
func Reader(r io.Reader) int {
	b := make([]byte, 1)
	n, _ := func() (int, error) { return r.Read(b) }()
	return n
}

//lean:trusted
func Address() string { return fmt.Sprintf("%p", new(int)) }

//lean:trusted
func AddressV() string { return fmt.Sprint([]*int{new(int)}) }

//lean:trusted
func AddressAny() string { var x any = new(int); return fmt.Sprint(x) }

//lean:trusted
func AddressInt() int { return int(uintptr(unsafe.Pointer(new(int)))) }

//lean:trusted
func AddressReflect() int { return int(reflect.ValueOf(new(int)).Pointer()) }

//lean:trusted
func Select() int {
	a, b := make(chan int, 1), make(chan int, 1)
	a <- 1
	b <- 2
	select {
	case x := <-a:
		return x
	case x := <-b:
		return x
	}
}

//lean:trusted
func First(m map[int]int) int {
	for k := range m {
		return k
	}
	return 0
}

//lean:trusted
func Mixed(m map[int]int) int {
	r := 0
	for k, v := range m {
		if k > 1 {
			r += v
		} else {
			r ^= v
		}
	}
	return r
}

//lean:trusted
func Floats(m map[int]float64) float64 {
	r := 0.0
	for _, v := range m {
		r += v
	}
	return r
}

//lean:trusted
func Unsorted(m map[int]int) []int { return slices.Collect(maps.Keys(m)) }

//lean:trusted
func Routines() int { return runtime.NumGoroutine() }

//lean:trusted
func Same(s string) string { return strings.ToUpper(s) }

//lean:trusted
func Hash(s string) string { h := sha256.Sum256([]byte(s)); return hex.EncodeToString(h[:]) }

//lean:trusted
func Match(s string) bool { return regexp.MustCompile("a").MatchString(s) }

//lean:trusted
func Year(s string) int { t, _ := time.Parse(time.RFC3339, s); return t.Year() }

//lean:trusted
func Env() string { return os.Getenv("HOME") }

//lean:trusted
func Sum(m map[int]int) int {
	r := 0
	for _, v := range m {
		if v > 1 {
			r += v
		}
	}
	return r
}

//lean:trusted
func Keys(m map[string]int) string {
	var ks []string
	for k := range m {
		ks = append(ks, k)
	}
	sort.Strings(ks)
	return strings.Join(ks, ",") + strings.Join(slices.Sorted(maps.Keys(m)), ",")
}

//lean:trusted
func Print(x any, n int) string { return fmt.Sprint(x, n) }

//lean:trusted
func Parse(s string) error {
	if s == "" {
		return io.EOF
	}
	return fmt.Errorf("%q: %w", s, io.EOF)
}

//lean:ensures true
func Twice() bool { return Rand() == Rand() }
