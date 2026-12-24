// Package trustedorderok has //lean:trusted functions with a loop over a map
// that gives the same for each order of the entries (issue #897): each one is
// a pure function.
package trustedorderok

import (
	"fmt"
	"math/big"
	"slices"
	"sort"
	"time"
)

//lean:trusted
func Copy(m map[int]int) int {
	x := map[int]int{}
	for k, v := range m {
		x[k] = v + 1
	}
	return x[1]
}

//lean:trusted
func Lengths(m map[int]string) int {
	r := 0
	for k, v := range m {
		if len(v) == 0 {
			continue
		}
		r += int(v[0])
		if k > 2 {
			r++
		} else {
			r--
		}
	}
	return r
}

//lean:trusted
func Sorted(m map[int]string) []string {
	var xs []string
	for _, v := range m {
		if len(v) > 1 {
			xs = append(xs, v)
		}
	}
	slices.Sort(xs)
	return xs
}

//lean:trusted
func Ints(m map[int]int) []int {
	var xs []int
	for k := range m {
		xs = append(xs, k)
	}
	sort.Ints(xs)
	return xs
}

//lean:trusted
func Percent(n int) string { return fmt.Sprintf("%d%% p, %+d pages", n, n) }

type pair struct{ a, b int }

//lean:trusted
func Struct() string { return fmt.Sprint(&pair{1, 2}, []pair{{1, 2}}) }

//lean:trusted
func Text(n int64) string { return fmt.Sprint(big.NewInt(n), time.Unix(n, 0).UTC()) }

//lean:trusted
func Error(err error) string { return fmt.Sprint(err) }
