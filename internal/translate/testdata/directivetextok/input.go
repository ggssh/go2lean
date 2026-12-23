// Package directivetextok has //lean:trusted functions with a reason, whose
// bodies have code that go2lean rejects in a translated function: it reads none of
// them (issue #890).
package directivetextok

import (
	"encoding/csv"
	"encoding/json"
	"flag"
	"net"
	"net/url"
	"strings"
)

//lean:trusted the map is not changed
func URL(v url.Values) int { return len(v["a"]) }

//lean:trusted a set that panics
func FlagSet() int {
	fs := flag.NewFlagSet("a", flag.PanicOnError)
	p := fs.Int("n", 1, "u")
	_ = fs.Parse(nil)
	return *p
}

//lean:trusted the name is the one of Flag2
func Flag1() { var x int; flag.IntVar(&x, "n", 1, "u") }

//lean:trusted the name is the one of Flag1
func Flag2() { var x int; flag.IntVar(&x, "n", 1, "u") }

//lean:trusted another separator
func CSV() int {
	r := csv.NewReader(strings.NewReader("a;b"))
	r.Comma = ';'
	x, _ := r.Read()
	return len(x)
}

//lean:trusted an IP from bytes
func Net() int { return len(net.IP{1, 2, 3, 4}) }

//lean:trusted the text of a float
func JSON() int {
	b, _ := json.Marshal([]float64{1})
	return len(b)
}

//lean:trusted up to the capacity
func Reslice(s []int) int { return len(s[:3]) }

//lean:may_panic
//lean:ensures true
func Run(v url.Values) int {
	Flag1()
	Flag2()
	return URL(v) + FlagSet() + CSV() + Net() + JSON() + Reslice(make([]int, 1, 3))
}
