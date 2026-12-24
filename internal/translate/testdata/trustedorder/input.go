// Package trustedorder has //lean:trusted functions with a loop over a map
// whose result can depend on the order of the entries (issue #897), or that
// read another input: each one is in GoIO.
package trustedorder

import (
	"fmt"
	"maps"
	"math/rand"
	"slices"
	"sort"
	"unsafe"
)

//lean:trusted
func Pointer(m map[int]int) int {
	r := 0
	p := &r
	for _, v := range m {
		if *p < 5 {
			r += v
		}
	}
	return r
}

type box struct{ n int }

//lean:trusted
func Field(m map[int]int) int {
	b := &box{}
	r := 0
	for k := range m {
		r += b.n
		b.n = k
	}
	return r
}

//lean:trusted
func AliasMap(m map[int]int) int {
	x := map[int]int{}
	y, _ := any(x).(map[int]int)
	for k := range m {
		x[k] = len(y)
	}
	return x[1]
}

//lean:trusted
func AliasElement(m map[int]int) int {
	x := map[int]int{}
	y, _ := any(x).(map[int]int)
	for k := range m {
		x[k] = y[1] + 1
	}
	return x[2]
}

//lean:trusted
func KeyChanged(m map[int]int) int {
	x := map[int]int{}
	for k, v := range m {
		k &= 1
		x[k] = v
	}
	return x[1]
}

//lean:trusted
func OtherKey(m map[int]int) int {
	x := map[int]int{}
	for k := range m {
		x[0] = k
	}
	return x[0]
}

//lean:trusted
func ValueKey(m map[int]int) int {
	x := map[int]int{}
	for k, v := range m {
		x[v] = k
	}
	return x[0]
}

//lean:trusted
func Slice(m map[int]int) int {
	x := make([]int, 9)
	for k, v := range m {
		x[v] = k
	}
	return x[0]
}

//lean:trusted
func Break(m map[int]int) int {
	r := 0
	for _, v := range m {
		r += v
		if v > 2 {
			break
		}
	}
	return r
}

//lean:trusted
func Label(m map[int]int) int {
	r := 0
out:
	for range 2 {
		for _, v := range m {
			if v > 2 {
				continue out
			}
			r += v
		}
	}
	return r
}

//lean:trusted
func Last(m map[int]int) int {
	r := 0
	for _, v := range m {
		r = v
	}
	return r
}

//lean:trusted
func Pair(m map[int]int) int {
	r, n := 0, 0
	for _, v := range m {
		r, n = v, n+1
	}
	return r + n
}

//lean:trusted
func Times(m map[int]int) int {
	r := 1
	for _, v := range m {
		r -= v
		r <<= 1
	}
	return r
}

//lean:trusted
func Strings(m map[int]string) string {
	r := ""
	for _, v := range m {
		r += v
	}
	return r
}

//lean:trusted
func Condition(m map[int]int) int {
	r, n := 0, 0
	for _, v := range m {
		if n < 2 {
			r += v
		}
		n++
	}
	return r
}

//lean:trusted
func Else(m map[int]int) int {
	r := 0
	for _, v := range m {
		if v > 2 {
			r++
		} else {
			r = v
		}
	}
	return r
}

//lean:trusted
func Counter(m map[int]int) []int {
	var xs []int
	n := 0
	for k := range m {
		n++
		xs = append(xs, k*n)
	}
	sort.Ints(xs)
	return xs
}

//lean:trusted
func SortsOther(m map[int]int, ys []int) []int {
	var xs []int
	for k := range m {
		xs = append(xs, k)
	}
	slices.Sort(slices.Clone(ys))
	return xs
}

//lean:trusted
func SortsPart(m map[int]int) []int {
	var xs, ys []int
	for k := range m {
		xs = append(xs, k)
	}
	sort.Ints(ys)
	return xs
}

//lean:trusted
func SortsBy(m map[int]int) []int {
	var xs []int
	for k := range m {
		xs = append(xs, k)
	}
	slices.Reverse(xs)
	return xs
}

//lean:trusted
func FloatValues(m map[int]float64) []float64 { return slices.Sorted(maps.Values(m)) }

//lean:trusted
func AppendFloats(m map[int]float64) []float64 {
	var xs []float64
	for _, v := range m {
		xs = append(xs, v)
	}
	slices.Sort(xs)
	return xs
}

//lean:trusted
func Source() int { return rand.New(rand.NewSource(1)).Int() }

//lean:trusted
func Verb(s []int) string { return fmt.Sprintf("%08p", s) }

//lean:trusted
func AddressString(s string) int { return int(uintptr(unsafe.Pointer(unsafe.StringData(s)))) }

//lean:trusted
func PointerToInt() string { return fmt.Sprint(new(int)) }

//lean:trusted
func Channel() string { return fmt.Sprint(make(chan int)) }

//lean:trusted
func UnsafeAddress() string { return fmt.Sprint(unsafe.Pointer(new(int))) }

//lean:trusted
func Reassigned(x any) string {
	x = new(int)
	return fmt.Sprint(x)
}

//lean:trusted
func Local() string {
	x := struct{ a any }{new(int)}
	return fmt.Sprint(x)
}
