package diff

import (
	"errors"
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// Calls in the cases of a switch and in the expression of a range loop
// (issue #68), and writes in the body of a range loop (issue #131).
//
// A switch: Go checks the cases from the top and stops at the first that
// matches, and in a case with a list it checks the expressions from the
// left and stops at the first that matches. So a later call, or an index
// that is out of range, does not run. Each case of the grid has a call or
// an index that panics in a case that Go does not reach for some inputs,
// and reaches for others.
//
// A range loop: Go evaluates the range expression one time, before the
// loop. Then it reads the elements of a slice from the memory of the slice
// at each pass, the elements of an array from a copy of the array, and the
// entries of a map from the map. The model reads them from a value. The
// range expression of the grid is a field, a field of a field, a field
// through a pointer, a parameter, a local copy of a field, a new local, a
// method that gives the field, a function that gives its parameter (also
// on a local copy of the field), a copy of the slice with the same
// pointers, or new memory. The elements are ints, pointers, the entries of
// a map, structs with a pointer, and arrays of ints and of pointers. The
// body writes, in the first pass, so that a later pass of Go can see it:
// nothing, an element through the place of the memory (or through the
// local copy), a new element, a call that writes an element, a method of
// the receiver that writes each field, an append in the memory, a delete,
// a new value of the range expression, or through the value of the loop: a
// write, a copy that is written, a store that is written, a call that
// writes, and a new value of a part of the value. Each case that go2lean
// accepts must give the same results in Go and in Lean.

// rcTypes are the types and the helpers of the cases.
const rcTypes = `
type PS struct{ p *N }

type RIn struct {
	sl  []int
	pts []*N
	mp  map[int]int
	ps  []PS
	ar  [2]int
	aps [2]*N
}

type R struct {
	sl  []int
	pts []*N
	mp  map[int]int
	ps  []PS
	ar  [2]int
	aps [2]*N
	in  RIn
	pin *RIn
	pt  *N
}

func mkPS() []PS {
	s := make([]PS, 2, 8)
	s[0] = PS{p: &N{x: 1}}
	s[1] = PS{p: &N{x: 2}}
	return s
}

func newR() *R {
	return &R{sl: mk(), pts: mkP(), mp: map[int]int{0: 1}, ps: mkPS(), ar: [2]int{1, 2}, aps: [2]*N{&N{x: 1}, &N{x: 2}},
		in:  RIn{sl: mk(), pts: mkP(), mp: map[int]int{0: 1}, ps: mkPS(), ar: [2]int{1, 2}, aps: [2]*N{&N{x: 1}, &N{x: 2}}},
		pin: &RIn{sl: mk(), pts: mkP(), mp: map[int]int{0: 1}, ps: mkPS(), ar: [2]int{1, 2}, aps: [2]*N{&N{x: 1}, &N{x: 2}}},
		pt:  &N{x: 1}}
}

func psx(s []PS, i int) int {
	if i >= len(s) || s[i].p == nil {
		return 0
	}
	return s[i].p.x
}

// dgIn gives the values of the first two elements of each field, one digit
// each.
func dgIn(sl []int, pts []*N, mp map[int]int, ps []PS, ar [2]int, aps [2]*N) int {
	n := at(sl)
	n = 10*n + at1(sl)
	n = 10*n + pt0(pts)
	n = 10*n + pt1(pts)
	n = 10*n + mp[0]
	n = 10*n + psx(ps, 0)
	n = 10*n + psx(ps, 1)
	n = 10*n + ar[0]
	n = 10*n + ar[1]
	n = 10*n + ptx(aps[0])
	n = 10*n + ptx(aps[1])
	return n
}

func (r *R) Sl() []int { return r.sl }

func (r *R) Pts() []*N { return r.pts }

func (r *R) Mp() map[int]int { return r.mp }

func (r *R) Ps() []PS { return r.ps }

// setAll writes the second element of each field.
func (r *R) setAll(v int) {
	r.sl[1] = v
	r.pts[1].x = v
	r.mp[0] = v
	r.ps[1].p.x = v
	r.ar[1] = v
	r.aps[1].x = v
}

func same(a []int) []int { return a }

func clone(a []int) []int {
	var b []int
	b = append(b, a...)
	return b
}

func cloneP(a []*N) []*N {
	var b []*N
	b = append(b, a...)
	return b
}

func clonePS(a []PS) []PS {
	var b []PS
	b = append(b, a...)
	return b
}

func fresh() []int { return []int{1, 2} }

func freshP() []*N { return []*N{&N{x: 1}, &N{x: 2}} }

func freshPS() []PS { return []PS{PS{p: &N{x: 1}}, PS{p: &N{x: 2}}} }

func set1(s []int, v int) {
	s[1] = v
}

func setM(m map[int]int, v int) {
	m[0] = v
}

func pos(x int) bool { return x > 0 }

func get(a []int, i int) int { return a[i] }
`

// rcKind is the element type of the range loop. X in a write is the place
// of the memory.
type rcKind struct {
	name   string
	fld    string // the field of R and RIn
	typ    string // the type of the field and of the parameter a
	mk     string // a new value
	dig    string // the digest of X
	read   string // the value of the element v that the loop adds
	method string // a method of R that gives the field, a copy of it with the same memory, and new memory
	clone  string
	fresh  string
	writes map[string]string
}

var rcKinds = []rcKind{
	{name: "int", fld: "sl", typ: "[]int", mk: "mk()", dig: "at(X) + 10*at1(X)", read: "v",
		method: "Sl", clone: "clone", fresh: "fresh()",
		writes: map[string]string{
			"elem":  "X[1] = 7",
			"cur":   "X[I] = 7",
			"move":  "X = X[1:]\n\t\t\tX[I] = 7",
			"call":  "set1(X, 7)",
			"app":   "X = append(X[:1], 7)",
			"ins":   "X = slices.Insert(X, 1, 7)",
			"sdel":  "X = slices.Delete(X, 0, 1)",
			"reset": "X = nil",
		}},
	{name: "ptr", fld: "pts", typ: "[]*N", mk: "mkP()", dig: "pt0(X) + 10*pt1(X)", read: "v.x",
		method: "Pts", clone: "cloneP", fresh: "freshP()",
		writes: map[string]string{
			"elem":  "X[1].x = 7",
			"new":   "X[1] = &N{x: 7}",
			"cur":   "X[I] = &N{x: 7}",
			"curx":  "X[I].x = 7",
			"call":  "setN(X[1], 7)",
			"app":   "X = append(X[:1], &N{x: 7})",
			"ins":   "X = slices.Insert(X, 1, &N{x: 7})",
			"reset": "X = nil",
			"value": "v.x = 7",
			"copy":  "q := v\n\t\t\tq.x = 7",
			"store": "r.pt = v\n\t\t\tr.pt.x = 8",
			"arg":   "setN(v, 7)",
			"vset":  "v = &N{x: 7}",
		}},
	{name: "map", fld: "mp", typ: "map[int]int", mk: "map[int]int{0: 1}", dig: "X[0]", read: "v",
		method: "Mp",
		writes: map[string]string{
			"elem":  "X[0] = 7",
			"cur":   "X[I] = 7",
			"call":  "setM(X, 7)",
			"del":   "delete(X, 0)",
			"reset": "X = nil",
		}},
	{name: "ps", fld: "ps", typ: "[]PS", mk: "mkPS()", dig: "psx(X, 0) + 10*psx(X, 1)", read: "v.p.x",
		method: "Ps", clone: "clonePS", fresh: "freshPS()",
		writes: map[string]string{
			"elem":  "X[1].p.x = 7",
			"new":   "X[1] = PS{p: &N{x: 7}}",
			"cur":   "X[I] = PS{p: &N{x: 7}}",
			"curp":  "X[I].p = &N{x: 7}",
			"curx":  "X[I].p.x = 7",
			"call":  "setN(X[1].p, 7)",
			"app":   "X = append(X[:1], PS{p: &N{x: 7}})",
			"ins":   "X = slices.Insert(X, 1, PS{p: &N{x: 7}})",
			"reset": "X = nil",
			"value": "v.p.x = 7",
			"copy":  "q := v\n\t\t\tq.p.x = 7",
			"store": "r.pt = v.p\n\t\t\tr.pt.x = 8",
			"arg":   "setN(v.p, 7)",
			"vset":  "v.p = &N{x: 7}",
		}},
	{name: "arr", fld: "ar", typ: "[2]int", mk: "[2]int{1, 2}", dig: "X[0] + 10*X[1]", read: "v",
		writes: map[string]string{
			"elem":  "X[1] = 7",
			"call":  "set1(X[:], 7)",
			"reset": "X = [2]int{7, 7}",
		}},
	{name: "aps", fld: "aps", typ: "[2]*N", mk: "[2]*N{&N{x: 1}, &N{x: 2}}", dig: "ptx(X[0]) + 10*ptx(X[1])", read: "v.x",
		writes: map[string]string{
			"elem":  "X[1].x = 7",
			"new":   "X[1] = &N{x: 7}",
			"call":  "setN(X[1], 7)",
			"reset": "X = [2]*N{&N{x: 7}, &N{x: 7}}",
			"value": "v.x = 7",
			"copy":  "q := v\n\t\t\tq.x = 7",
			"store": "r.pt = v\n\t\t\tr.pt.x = 8",
			"arg":   "setN(v, 7)",
			"vset":  "v = &N{x: 7}",
		}},
}

// rcSource is the range expression of a case: pre declares the locals
// that it uses, home is the place of its memory (X in the writes), and post
// reads a new local after the loop. ok is false if the kind has none.
type rcSource struct {
	name string
	make func(k rcKind) (pre, expr, home, post string, ok bool)
}

var rcSources = []rcSource{
	// Places: the range expression of issue #131.
	{"var", func(k rcKind) (string, string, string, string, bool) {
		return "", "r." + k.fld, "r." + k.fld, "", true
	}},
	{"in", func(k rcKind) (string, string, string, string, bool) {
		return "", "r.in." + k.fld, "r.in." + k.fld, "", true
	}},
	{"pin", func(k rcKind) (string, string, string, string, bool) {
		return "", "r.pin." + k.fld, "r.pin." + k.fld, "", true
	}},
	{"param", func(k rcKind) (string, string, string, string, bool) {
		return "", "a", "a", "", true
	}},
	// A local copy of the field, written through the field.
	{"local", func(k rcKind) (string, string, string, string, bool) {
		return "\tb := r." + k.fld + "\n", "b", "r." + k.fld, "", true
	}},
	// The same, written through the copy.
	{"localw", func(k rcKind) (string, string, string, string, bool) {
		return "\tb := r." + k.fld + "\n", "b", "b", "", true
	}},
	// A new local, read after the loop.
	{"new", func(k rcKind) (string, string, string, string, bool) {
		return "\tb := " + k.mk + "\n", "b", "b", "\tn = 100*n + " + strings.ReplaceAll(k.dig, "X", "b") + "\n", true
	}},
	// Calls: the range expressions of issue #68.
	{"method", func(k rcKind) (string, string, string, string, bool) {
		return "", "r." + k.method + "()", "r." + k.fld, "", k.method != ""
	}},
	{"same", func(k rcKind) (string, string, string, string, bool) {
		return "", "same(a)", "a", "", k.name == "int"
	}},
	{"samelocal", func(k rcKind) (string, string, string, string, bool) {
		return "\tb := r.sl\n", "same(b)", "r.sl", "", k.name == "int"
	}},
	{"clone", func(k rcKind) (string, string, string, string, bool) {
		return "", k.clone + "(r." + k.fld + ")", "r." + k.fld, "", k.clone != ""
	}},
	{"fresh", func(k rcKind) (string, string, string, string, bool) {
		return "", k.fresh, "r." + k.fld, "", k.fresh != ""
	}},
}

// rcWrites are the writes of the body: the names of rcKind.writes, and
// rcall, a method of the receiver that writes each field. The writes
// through the value (value to vset) are the same for each home, so only
// the first local source has them.
var rcWrites = []string{"none", "elem", "new", "cur", "curp", "curx", "move", "call", "rcall", "app", "ins", "sdel", "del", "reset", "value", "copy", "store", "arg", "vset"}

var rcValueWrites = map[string]bool{"value": true, "copy": true, "store": true, "arg": true, "vset": true}

// rcExcluded are the cases that the test does not run, with the reason for
// each.
var rcExcluded = map[string]string{}

func rangeCallCases() []aliasCase {
	var out []aliasCase
	for _, k := range rcKinds {
		for _, s := range rcSources {
			pre, expr, home, post, ok := s.make(k)
			if !ok {
				continue
			}
			for _, w := range rcWrites {
				var write string
				switch {
				case w == "none":
				case w == "rcall":
					write = "r.setAll(7)"
				case rcValueWrites[w] && s.name == "localw":
					continue
				default:
					write = strings.ReplaceAll(k.writes[w], "X", home)
					if write == "" {
						continue
					}
				}
				name := strings.Join([]string{"rc", k.name, s.name, w}, "_")
				var b strings.Builder
				fmt.Fprintf(&b, "package aliasgen\n\n")
				if strings.Contains(write, "slices.") {
					fmt.Fprintf(&b, "import \"slices\"\n\n")
				}
				fmt.Fprintf(&b, "func case_%s(r *R, a %s) int {\n%s\tn := 0\n", name, k.typ, pre)
				key := "_"
				if strings.Contains(write, "[I]") {
					key = "i"
					write = strings.ReplaceAll(write, "[I]", "[i]")
				}
				fmt.Fprintf(&b, "\tfor %s, v := range %s {\n", key, expr)
				if write != "" {
					fmt.Fprintf(&b, "\t\tif n == 0 {\n\t\t\t%s\n\t\t}\n", write)
				}
				fmt.Fprintf(&b, "\t\tn = 10*n + %s\n\t}\n%s\treturn n\n}\n\n", k.read, post)
				fmt.Fprintf(&b, "func Case_%s() (int, int, int, int, int, int) {\n\tr := newR()\n\ta := %s\n", name, k.mk)
				fmt.Fprintf(&b, "\tres := case_%s(r, a)\n", name)
				fmt.Fprintf(&b, "\treturn res, dgIn(r.sl, r.pts, r.mp, r.ps, r.ar, r.aps), dgIn(r.in.sl, r.in.pts, r.in.mp, r.in.ps, r.in.ar, r.in.aps),\n")
				fmt.Fprintf(&b, "\t\tdgIn(r.pin.sl, r.pin.pts, r.pin.mp, r.pin.ps, r.pin.ar, r.pin.aps), ptx(r.pt), %s\n}\n", strings.ReplaceAll(k.dig, "X", "a"))
				out = append(out, aliasCase{name, b.String()})
			}
		}
	}
	return out
}

// rcEscapes are more cases of range loops: the value of a range over a
// parameter of pointers leaves a function that writes no pointer, as a
// result, in a slice that it returns, and as the argument of a call that
// only reads it, and the callers write through the result; a write through
// the value of a range over a map of pointers; a function literal that
// writes the memory of the loop; a range with no value; and nested loops.
var rcEscapes = []aliasCase{
	{"rcx_find", `package aliasgen

func rcFind(s []*N, x int) *N {
	for _, v := range s {
		if v.x == x {
			return v
		}
	}
	return nil
}

func Case_rcx_find() (int, int) {
	r := newR()
	p := rcFind(r.pts, 2)
	p.x = 7
	return pt1(r.pts), p.x
}
`},
	{"rcx_collect", `package aliasgen

func rcCollect(s []*N) []*N {
	var out []*N
	for _, v := range s {
		out = append(out, v)
	}
	return out
}

func Case_rcx_collect() (int, int) {
	r := newR()
	c := rcCollect(r.pts)
	c[1].x = 7
	return pt1(r.pts), pt1(c)
}
`},
	{"rcx_read", `package aliasgen

func rcSum(s []*N) int {
	n := 0
	for _, v := range s {
		n = 10*n + ptx(v)
	}
	return n
}

func Case_rcx_read() (int, int) {
	r := newR()
	return rcSum(r.pts), pt1(r.pts)
}
`},
	{"rcx_mapptr", `package aliasgen

func rcMapPtr(m map[int]*N) int {
	n := 0
	for _, v := range m {
		v.x = 7
		n += v.x
	}
	return n
}

func Case_rcx_mapptr() (int, int) {
	m := map[int]*N{0: &N{x: 1}}
	n := rcMapPtr(m)
	return n, m[0].x
}
`},
	{"rcx_lit", `package aliasgen

func rcLit(r *R) int {
	set := func() { r.sl[1] = 7 }
	n := 0
	for _, v := range r.sl {
		if n == 0 {
			set()
		}
		n = 10*n + v
	}
	return n
}

func Case_rcx_lit() (int, int) {
	r := newR()
	n := rcLit(r)
	return n, at1(r.sl)
}
`},
	{"rcx_litp", `package aliasgen

func rcLitP(r *R) int {
	set := func() { r.pts[1].x = 7 }
	n := 0
	for _, v := range r.pts {
		if n == 0 {
			set()
		}
		n = 10*n + v.x
	}
	return n
}

func Case_rcx_litp() (int, int) {
	r := newR()
	n := rcLitP(r)
	return n, pt1(r.pts)
}
`},
	{"rcx_index", `package aliasgen

func rcIndex(r *R) int {
	n := 0
	for i := range r.pts {
		r.pts[1].x = 7
		n = 10*n + r.pts[i].x
	}
	for i := range r.in.sl {
		r.in.sl[1] = 8
		n = 10*n + r.in.sl[i]
	}
	return n
}

func Case_rcx_index() (int, int, int) {
	r := newR()
	n := rcIndex(r)
	return n, pt1(r.pts), at1(r.in.sl)
}
`},
	{"rcx_nested", `package aliasgen

func rcNested(r *R) int {
	n := 0
	for _, s := range r.ps {
		for _, v := range r.pts {
			n = 10*n + v.x + s.p.x
		}
		r.pts[1].x = 7
	}
	return n
}

func Case_rcx_nested() (int, int) {
	r := newR()
	n := rcNested(r)
	return n, pt1(r.pts)
}
`},
}

// switchCases: the switches of the grid, each with inputs where Go stops
// before the call or the index that panics, and inputs where it reaches
// it. The parameters are x int and a []int.
var switchCases = []struct {
	name string
	body string
	args []string
}{
	// A call in the second case: get(a, -x) panics for x = 0.
	{"notag", `switch {
	case pos(x):
		return 1
	case get(a, -x) > 0:
		return 2
	default:
		return 3
	}`, []string{"1, []int{5}", "0, []int{5}", "-1, []int{5}", "-1, []int{5, 0}"}},
	// Two calls in one case: get(a, 3) panics if get(a, 0) is not x.
	{"list", `switch x {
	case get(a, 0), get(a, 3):
		return 1
	case get(a, 1):
		return 2
	}
	return 3`, []string{"1, []int{1, 2}", "2, []int{1, 2}", "4, []int{1, 2, 3, 4}", "5, []int{1, 2, 3, 4}"}},
	// Indexes in a list: a[3] panics if a[0] is not x.
	{"index", `switch x {
	case a[0], a[3]:
		return 1
	}
	return 2`, []string{"1, []int{1, 2}", "2, []int{1, 2}", "4, []int{1, 2, 3, 4}"}},
	// Three expressions, the last with a call that panics.
	{"three", `n := 0
	switch {
	case x == 1, pos(x - 1), get(a, x) > 0:
		n = 1
	case len(a) > 1:
		n = 2
	}
	return n`, []string{"1, nil", "3, nil", "0, []int{1}", "-1, []int{1, 2}", "-2, nil"}},
	// A call in the tag, and a later case with a call.
	{"tag", `switch get(a, 0) {
	case x:
		return 1
	case get(a, 1):
		return 2
	}
	return 3`, []string{"1, []int{1}", "2, []int{1}", "2, []int{1, 2}", "0, nil"}},
}

func switchCallCases() []aliasCase {
	var out []aliasCase
	for _, s := range switchCases {
		for i, args := range s.args {
			name := fmt.Sprintf("sw_%s_%d", s.name, i)
			var b strings.Builder
			fmt.Fprintf(&b, "package aliasgen\n\n")
			fmt.Fprintf(&b, "func case_%s(x int, a []int) int {\n\t%s\n}\n\n", name, s.body)
			fmt.Fprintf(&b, "func Case_%s() int {\n\treturn case_%s(%s)\n}\n", name, name, args)
			out = append(out, aliasCase{name, b.String()})
		}
	}
	return out
}

// TestCallsInCasesAndRanges is the differential test of issue #68.
func TestCallsInCasesAndRanges(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	cases := append(switchCallCases(), rangeCallCases()...)
	cases = append(cases, rcEscapes...)
	all := t.TempDir()
	writeAliasPkg(t, all, cases)
	rejected := map[string]string{}
	_, err := translate.Dir(all, translate.Options{})
	var joined interface{ Unwrap() []error }
	if err != nil && !errors.As(err, &joined) {
		t.Fatal(err)
	}
	if joined != nil {
		for _, e := range joined.Unwrap() {
			var te *translate.Error
			if !errors.As(e, &te) {
				t.Fatal(e)
			}
			base := filepath.Base(te.Pos.Filename)
			name, ok := strings.CutPrefix(strings.TrimSuffix(base, ".go"), "case_")
			if !ok {
				t.Fatalf("an error outside the cases: %v", te)
			}
			if rejected[name] == "" {
				rejected[name] = strings.SplitN(te.Msg, "\n", 2)[0]
			}
		}
	}
	var run []aliasCase
	for _, c := range cases {
		switch {
		case rejected[c.name] != "" && strings.HasPrefix(c.name, "sw_"):
			t.Errorf("%s is rejected: %s", c.name, rejected[c.name])
		case rejected[c.name] != "":
			t.Logf("rejected %s: %s", c.name, rejected[c.name])
		case rcExcluded[c.name] != "":
			t.Logf("excluded %s: %s", c.name, rcExcluded[c.name])
		default:
			run = append(run, c)
		}
	}
	// Each source of a range loop has cases that go2lean accepts.
	for _, s := range rcSources {
		n := 0
		for _, c := range run {
			if parts := strings.Split(c.name, "_"); parts[0] == "rc" && parts[2] == s.name {
				n++
			}
		}
		if n == 0 {
			t.Errorf("no range case over %s is accepted", s.name)
		}
	}
	t.Logf("%d cases: %d rejected, %d excluded, %d run", len(cases), len(rejected), len(rcExcluded), len(run))
	dir := t.TempDir()
	writeAliasPkg(t, dir, run)
	rep, err := Run(dir, Options{LeanDir: lean, Cases: 1, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < len(run) {
		t.Errorf("%d calls, want %d or more", rep.Calls, len(run))
	}
	for _, m := range rep.Mismatches {
		name := strings.TrimSuffix(strings.TrimPrefix(m.Call, "Case_"), "()")
		for _, c := range run {
			if c.name == name {
				t.Errorf("%s: Go %s, Lean %s\n%s", m.Call, m.Go, m.Lean, c.src)
			}
		}
	}
}
