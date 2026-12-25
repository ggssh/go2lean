// Package selftypereject has types that contain themselves, which Lean
// cannot define.
package selftypereject

type (
	list  []list
	tree  struct{ kids []tree }
	node  struct{ kids map[string]node }
	inner struct{ kids map[string]map[string]inner }
	array map[string][2]array
	call  map[string][]func(call) int
	ret   func() ret
	key   struct{ kids map[*key]int }
	first struct{ m second }
	ptrs  struct{ kids [2]*ptrs }
)

type second map[string]first

func List(x list) int   { return len(x) }
func Tree(x tree) int   { return len(x.kids) }
func Node(x node) int   { return len(x.kids) }
func Inner(x inner) int { return len(x.kids) }
func Array(x array) int { return len(x) }
func Call(x call) int   { return len(x) }
func Ret(x ret) int     { return 1 }
func Key(x key) int     { return len(x.kids) }
func First(x first) int { return len(x.m) }
func Ptrs(x ptrs) int   { return len(x.kids) }

// flat has two fields of one type, and does not contain itself.
type flat struct {
	a, b map[string][]int
	c    []func(int) int
}

func Flat(x flat) int { return len(x.a) + len(x.b) }
