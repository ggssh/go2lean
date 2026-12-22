package translate

import (
	"go/types"
	"strings"
	"testing"
)

const sortCallbackSource = `package p
import "sort"
type order []int
func (v order) Len() int      { return len(v) }
func (v order) Swap(i, j int) { v[i], v[j] = v[j], v[i] }
`

func TestSortCallbackDependencies(t *testing.T) {
	const caller = `func Sort(v []int) { sort.Sort(order(v)) }
func (v order) Less(i, j int) bool { return helper(v[i], v[j]) }
`
	const contract = "//lean:ensures true\n"
	t.Run("order definitions", func(t *testing.T) {
		src := sortCallbackSource + contract + caller + "func helper(x, y int) bool { return x < y }"
		res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
		if err != nil {
			t.Fatal(err)
		}
		helper := strings.Index(res.Gen, "def helper ")
		sort := strings.Index(res.Gen, "def «Sort» ")
		if helper < 0 || sort < helper {
			t.Fatalf("expected helper before Sort, got\n%s", res.Gen)
		}
	})
	const blocked = `func helper(x, y int) bool {
	for x < y { x++ }
	return x < y
}
`
	t.Run("report reachable failure", func(t *testing.T) {
		src := sortCallbackSource + contract + caller + blocked
		_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
		if err == nil || !strings.Contains(err.Error(), "needs a //lean:decreases") {
			t.Fatalf("expected helper loop diagnostic, got %v", err)
		}
	})
	t.Run("omit unreachable caller", func(t *testing.T) {
		src := sortCallbackSource + caller + blocked
		res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{Imported: true})
		if err != nil {
			t.Fatal(err)
		}
		obj := res.Package.Scope().Lookup("Sort").(*types.Func)
		if reason := res.why[funcKey(obj)]; !strings.Contains(reason, "uses helper, which is left out") {
			t.Fatalf("expected omission through helper, got %q", reason)
		}
	})
}

func TestSortCallbackExpansion(t *testing.T) {
	const caller = "//lean:ensures true\nfunc Sort(v []int) { sort.Sort(order(v)) }\n"
	tests := []struct{ name, source string }{
		{"self", `func (v order) Less(i, j int) bool {
			x := []int{v[i], v[j]}
			sort.Sort(order(x))
			return x[0] < x[1]
		}`},
		{"mutual", `type other []int
		func (v other) Len() int      { return len(v) }
		func (v other) Swap(i, j int) { v[i], v[j] = v[j], v[i] }
		func (v order) Less(i, j int) bool {
			x := []int{v[i], v[j]}
			sort.Stable(other(x))
			return x[0] < x[1]
		}
		func (v other) Less(i, j int) bool {
			x := []int{v[i], v[j]}
			sort.Sort(order(x))
			return x[0] < x[1]
		}`},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			src := sortCallbackSource + caller + test.source
			_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
			if err == nil || !strings.Contains(err.Error(), "recursive expansion of the Less method of order") {
				t.Fatalf("expected rejection of the recursive comparator, got %v", err)
			}
		})
	}
	const repeat = `
	func (v order) Less(i, j int) bool { return v[i] < v[j] }
	//lean:ensures true
	func Sort(v []int) {
		sort.Sort(order(v))
		sort.Stable(order(v))
	}
	`
	if _, err := Sources(map[string][]byte{"input.go": []byte(sortCallbackSource + repeat)}, Options{}); err != nil {
		t.Fatalf("nonrecursive repeated Sort and Stable: %v", err)
	}
}

func TestLocalSortDoesNotReachLess(t *testing.T) {
	const src = `package sort

type order []int
func (v order) Len() int      { return len(v) }
func (v order) Swap(i, j int) { v[i], v[j] = v[j], v[i] }
func (v order) Less(i, j int) bool { return unsupported(v[i]) }
func unsupported(x int) bool {
	for x < 4 { x++ }
	return x == 4
}
func Sort(v order) int { return len(v) }
//lean:ensures true
func Local(v []int) int { return Sort(order(v)) }
`
	res, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(res.Gen, "def Local ") || strings.Contains(res.Gen, "def order.Less ") {
		t.Fatalf("expected the ordinary local call with no comparator, got\n%s", res.Gen)
	}
}

func TestSortCallbackRejectsLocalReverse(t *testing.T) {
	const src = `package sort

import stdsort "sort"

type order []int
func (v order) Len() int           { return len(v) }
func (v order) Swap(i, j int)      { v[i], v[j] = v[j], v[i] }
func (v order) Less(i, j int) bool { return v[i] < v[j] }

type reverser struct{ marker int }
func (r reverser) Reverse(v order) order { return order{3, 2, 1} }

//lean:ensures true
func Stable(v []int) {
	r := reverser{}
	stdsort.Stable(r.Reverse(order(v)))
}
`
	_, err := Sources(map[string][]byte{"input.go": []byte(src)}, Options{})
	if err == nil || !strings.Contains(err.Error(), "sort.Stable of a value that is not T(x)") {
		t.Fatalf("expected rejection of a local Reverse method in sort.Stable, got %v", err)
	}
}
