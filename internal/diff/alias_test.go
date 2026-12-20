package diff

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The differential test of aliasing (issues #104, #87 and #88). It makes small
// Go functions that copy a slice, a map, a pointer or a struct with a slice
// in it from a source into a destination, and then use each of the two
// names: not at all, a read, a write, or (for a slice) an append. Its
// caller then reads all the memory of the arguments (digest), so that a
// write that the function does not read is seen too. Each function that
// go2lean accepts must give the same results in Go and in the Lean model:
// the model has no shared memory, so an accepted function where the two
// names share memory and a read sees the write is a hole in the checks of
// shared memory. The moves and the copies that are not written (issue #87)
// are the cells where the source is not used after the copy, or where
// neither name is written.
//
// The grid is enumerated, not random: each kind × source × destination ×
// use of the source × use of the destination. A source or a destination
// that does not exist for a kind (*p for a map) is not in the grid. The
// slices have more capacity than length (mk), so that an append in Go
// writes the memory that the other name has, as it does in real programs.

// aliasKind is a type whose copies share memory.
type aliasKind struct {
	name  string // the field of T and of Box with this type
	typ   string
	val   string                   // a new value
	write func(x, v string) string // a write of v to the memory past the value
	read  func(string) string      // a read of the same memory
	isNil func(string) string      // a test that reads only the value
	grow  func(string) string      // an append to the slice of x, or nil
	dig   func(string) string      // the digest of a value, for a parameter
}

var aliasKinds = []aliasKind{
	{"sl", "[]int", "mk()",
		func(x, v string) string { return x + "[0] = " + v },
		func(x string) string { return x + "[0] + 10*" + x + "[len(" + x + ")-1]" },
		isEmpty,
		func(x string) string { return x + " = append(" + x + ", 6)" },
		func(x string) string { return "at(" + x + ")" }},
	{"mp", "map[int]int", "map[int]int{0: 1}",
		func(x, v string) string { return x + "[0] = " + v },
		func(x string) string { return x + "[0]" },
		isNil, nil,
		func(x string) string { return x + "[0]" }},
	{"pt", "*N", "&N{x: 1}",
		func(x, v string) string { return x + ".x = " + v },
		func(x string) string { return x + ".x" },
		isNil, nil,
		func(x string) string { return "ptx(" + x + ")" }},
	{"st", "S", "S{items: mk()}",
		func(x, v string) string { return x + ".items[0] = " + v },
		func(x string) string { return x + ".items[0] + 10*" + x + ".items[len(" + x + ".items)-1]" },
		func(x string) string { return isEmpty(x + ".items") },
		func(x string) string { return x + ".items = append(" + x + ".items, 6)" },
		func(x string) string { return "at(" + x + ".items)" }},
}

func isNil(x string) string { return x + " == nil" }

// isEmpty: go2lean has no comparison of a slice with nil.
func isEmpty(x string) string { return "len(" + x + ") == 0" }

// aliasSource is where the value comes from: the expression that gives it,
// the place that names the memory after the copy, and the statements before.
type aliasSource struct {
	name string
	// make gives the parameters of the function (after t, u *T), the
	// statements before the copy, the value, and the place of the source;
	// ok is false if the kind has no such source.
	make func(k aliasKind) (params, pre, val, place string, ok bool)
	// loop: the copy is in the body of a loop: a range over t.<k>s, or
	// for range 2, or in a function literal that runs two times.
	loop string
}

var aliasSources = []aliasSource{
	{name: "param", make: func(k aliasKind) (string, string, string, string, bool) {
		return ", a " + k.typ, "", "a", "a", true
	}},
	{name: "field", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "t." + k.name, "t." + k.name, true
	}},
	{name: "elem", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "t." + k.name + "s[0]", "t." + k.name + "s[0]", true
	}},
	{name: "deref", make: func(k aliasKind) (string, string, string, string, bool) {
		if k.name != "st" {
			return "", "", "", "", false
		}
		return "", "", "*t.pst", "t.pst", true
	}},
	{name: "range", loop: "range", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "v", "t." + k.name + "s[0]", true
	}},
	{name: "call", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "", "get(t)", "t." + k.name, true
	}},
	{name: "new", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "\tv := " + k.val + "\n", "v", "v", true
	}},
	// A local copy of a field, copied again: a move of v moves the memory
	// of t.<k> (issue #87).
	{name: "local", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "\tv := t." + k.name + "\n", "v", "v", true
	}},
	// A new local copied in each pass of a loop: the copy in the second
	// pass is a second name for the first (issue #87).
	{name: "loop", loop: "count", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "\tv := " + k.val + "\n", "v", "v", true
	}},
	// A new local copied in a function literal that runs two times.
	{name: "closure", loop: "lit", make: func(k aliasKind) (string, string, string, string, bool) {
		return "", "\tv := " + k.val + "\n", "v", "v", true
	}},
}

// aliasDest is where the value goes: the statement before the copy, the
// copy of the value e, and the places that name the copy for a write and
// for a read (the last element of an append: the copy of the last pass of
// a loop).
type aliasDest struct {
	name string
	// make gives the declarations before the copy, the copy, and the
	// places; ok is false if the kind has no such destination.
	make func(k aliasKind, e string, loop bool) (decl, store, wplace, rplace string, ok bool)
	// local: the copy is a local that the function uses after the copy
	// in a test that reads no shared memory.
	local bool
}

func sameAt(decl, store, place string) (string, string, string, string, bool) {
	return decl, store, place, place, true
}

var aliasDests = []aliasDest{
	{"local", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		if loop {
			return sameAt("\tvar d "+k.typ+"\n", "d = "+e, "d")
		}
		return sameAt("", "d := "+e, "d")
	}, true},
	{"field", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return sameAt("", "u."+k.name+" = "+e, "u."+k.name)
	}, false},
	{"elem", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return sameAt("", "u."+k.name+"s[0] = "+e, "u."+k.name+"s[0]")
	}, false},
	{"append", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return "\tvar l []" + k.typ + "\n", "l = append(l, " + e + ")", "l[0]", "l[len(l)-1]", true
	}, false},
	{"lit", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return sameAt("\tvar w Box\n", "w = Box{"+k.name+": "+e+"}", "w."+k.name)
	}, true},
	{"storedlit", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return sameAt("", "u.bx = Box{"+k.name+": "+e+"}", "u.bx."+k.name)
	}, false},
	{"mapval", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return sameAt("\tmm := map[int]"+k.typ+"{}\n", "mm[0] = "+e, "mm[0]")
	}, false},
	// A literal in a literal (issue #87).
	{"deeplit", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		return sameAt("\tvar w Wrap\n", "w = Wrap{b: Box{"+k.name+": "+e+"}}", "w.b."+k.name)
	}, true},
	// The result of append on the value (issue #87, R7).
	{"appendof", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		if k.name != "sl" {
			return "", "", "", "", false
		}
		return sameAt("\tvar d []int\n", "d = append("+e+", 5)", "d")
	}, true},
	// A copy that is then a part of itself: d = d[0:] (issue #87).
	{"resliced", func(k aliasKind, e string, loop bool) (string, string, string, string, bool) {
		if k.name != "sl" {
			return "", "", "", "", false
		}
		return sameAt("\tvar d []int\n", "d = "+e+"\n\t\td = d[0:]", "d")
	}, true},
}

// aliasUses are the uses of a name after the copy.
var aliasUses = []string{"none", "read", "write", "grow"}

const aliasTypes = `package aliasgen

type N struct{ x int }

type S struct{ items []int }

type Box struct {
	sl []int
	mp map[int]int
	pt *N
	st S
}

type Wrap struct{ b Box }

type T struct {
	sl  []int
	mp  map[int]int
	pt  *N
	st  S
	sls [][]int
	mps []map[int]int
	pts []*N
	sts []S
	pst *S
	bx  Box
	n   N
	ns  []N
}

// mk gives a new slice with room to append, so that an append writes the
// memory of the slice, as in Go programs.
func mk() []int {
	s := make([]int, 2, 8)
	s[0] = 1
	s[1] = 2
	return s
}

// digest gives the values that the elements of t start with, one digit
// each (9 for none), so that the test sees each write that the caller of a
// case can see.
func digest(t *T) int {
	n := 0
	n = n*10 + dg(len(t.sl) > 0, at(t.sl))
	n = n*10 + dg(len(t.mp) > 0, t.mp[0])
	n = n*10 + dg(t.pt != nil, ptx(t.pt))
	n = n*10 + dg(len(t.st.items) > 0, at(t.st.items))
	n = n*10 + dg(len(t.sls) > 0 && len(t.sls[0]) > 0, at0(t.sls))
	n = n*10 + dg(len(t.mps) > 0 && len(t.mps[0]) > 0, mp0(t.mps))
	n = n*10 + dg(len(t.pts) > 0 && t.pts[0] != nil, pt0(t.pts))
	n = n*10 + dg(len(t.sts) > 0 && len(t.sts[0].items) > 0, st0(t.sts))
	n = n*10 + dg(t.pst != nil && len(t.pst.items) > 0, pst(t.pst))
	n = n*10 + dg(len(t.bx.sl) > 0, at(t.bx.sl))
	n = n*10 + dg(len(t.bx.mp) > 0, t.bx.mp[0])
	n = n*10 + dg(t.bx.pt != nil, ptx(t.bx.pt))
	n = n*10 + dg(len(t.bx.st.items) > 0, at(t.bx.st.items))
	n = n*10 + dg(len(t.sl) > 1, at1(t.sl))
	n = n*10 + t.n.x
	n = n*10 + dg(len(t.ns) > 0, nx(t.ns, 0))
	n = n*10 + dg(len(t.ns) > 1, nx(t.ns, 1))
	n = n*10 + dg(len(t.pts) > 1 && t.pts[1] != nil, pt1(t.pts))
	return n
}

func at1(s []int) int {
	if len(s) < 2 {
		return 0
	}
	return s[1]
}

func nx(s []N, i int) int {
	if i < 0 || i >= len(s) {
		return 0
	}
	return s[i].x
}

func pt1(s []*N) int {
	if len(s) < 2 {
		return 0
	}
	return ptx(s[1])
}

// setN and fill write through their argument: a call that writes through
// an alias (issue #86).
func setN(p *N, v int) {
	p.x = v
}

func fill(s []int, v int) {
	s[0] = v
}

// first reads its argument: a part of a slice as the argument of a call
// that only reads it (issue #86).
func first(s []int) int {
	return s[0]
}


func dg(ok bool, x int) int {
	if !ok {
		return 9
	}
	return x
}

func at(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return s[0]
}

func ptx(p *N) int {
	if p == nil {
		return 0
	}
	return p.x
}

func at0(s [][]int) int {
	if len(s) == 0 {
		return 0
	}
	return at(s[0])
}

func mp0(s []map[int]int) int {
	if len(s) == 0 {
		return 0
	}
	return s[0][0]
}

func pt0(s []*N) int {
	if len(s) == 0 {
		return 0
	}
	return ptx(s[0])
}

func st0(s []S) int {
	if len(s) == 0 {
		return 0
	}
	return at(s[0].items)
}

func pst(p *S) int {
	if p == nil {
		return 0
	}
	return at(p.items)
}

func newT() *T {
	return &T{sl: mk(), mp: map[int]int{0: 1}, pt: &N{x: 1}, st: S{items: mk()},
		sls: [][]int{mk()}, mps: []map[int]int{{0: 1}}, pts: []*N{&N{x: 1}, &N{x: 2}}, sts: []S{{items: mk()}},
		pst: &S{items: mk()}, n: N{x: 1}, ns: mkN()}
}

// mkN gives a new slice of structs with room to append.
func mkN() []N {
	s := make([]N, 2, 8)
	s[0].x = 1
	s[1].x = 2
	return s
}

`

// aliasCase is one function of the grid: case_<name> does the copy and
// the uses, and Case_<name> calls it on new values.
type aliasCase struct {
	name string
	src  string
}

func aliasCases() []aliasCase {
	var out []aliasCase
	for _, k := range aliasKinds {
		for _, s := range aliasSources {
			params, pre, val, srcPlace, ok := s.make(k)
			if !ok {
				continue
			}
			for _, d := range aliasDests {
				if _, _, _, _, ok := d.make(k, val, s.loop != ""); !ok {
					continue
				}
				for _, us := range aliasUses {
					for _, ud := range aliasUses {
						if us == "none" && ud == "none" || k.grow == nil && (us == "grow" || ud == "grow") {
							continue
						}
						// Go cannot assign to a field of a map entry.
						if k.name == "st" && d.name == "mapval" && ud == "grow" {
							continue
						}
						name := strings.Join([]string{k.name, s.name, d.name, us, ud}, "_")
						out = append(out, aliasCase{name, aliasCaseSrc(name, k, s, d, us, ud, params, pre, val, srcPlace)})
					}
				}
			}
		}
	}
	return out
}

func aliasCaseSrc(name string, k aliasKind, s aliasSource, d aliasDest, us, ud, params, pre, val, srcPlace string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "package aliasgen\n\n")
	e := val
	if s.name == "call" {
		// The getter is in the file of the case: for a pointer, go2lean
		// rejects it.
		fmt.Fprintf(&b, "func get_%s(t *T) %s { return t.%s }\n\n", name, k.typ, k.name)
		e = "get_" + name + "(t)"
	}
	decl, store, dstW, dstR, _ := d.make(k, e, s.loop != "")
	fmt.Fprintf(&b, "func case_%s(t, u *T%s) int {\n", name, params)
	b.WriteString(pre)
	b.WriteString(decl)
	switch s.loop {
	case "range":
		fmt.Fprintf(&b, "\tfor _, v := range t.%ss {\n\t\t%s\n\t}\n", k.name, store)
	case "count":
		fmt.Fprintf(&b, "\tfor range 2 {\n\t\t%s\n\t}\n", store)
	case "lit":
		fmt.Fprintf(&b, "\tf := func() {\n\t\t%s\n\t}\n\tf()\n\tf()\n", store)
	default:
		fmt.Fprintf(&b, "\t%s\n", strings.ReplaceAll(store, "\n\t\t", "\n\t"))
	}
	if d.local {
		// A use of the copy that reads no shared memory, so that a local
		// copy is used in Go also when neither name is used after it.
		fmt.Fprintf(&b, "\tif %s {\n\t\treturn -1\n\t}\n", k.isNil(dstR))
	}
	use := func(u, w, v string) {
		switch u {
		case "write":
			fmt.Fprintf(&b, "\t%s\n", k.write(w, v))
		case "grow":
			fmt.Fprintf(&b, "\t%s\n", k.grow(w))
		}
	}
	use(us, srcPlace, "7")
	use(ud, dstW, "8")
	var reads []string
	if us == "read" {
		reads = append(reads, "100*("+k.read(srcPlace)+")")
	}
	if ud == "read" {
		reads = append(reads, k.read(dstR))
	}
	if len(reads) == 0 {
		reads = append(reads, "0")
	}
	fmt.Fprintf(&b, "\treturn %s\n}\n\n", strings.Join(reads, " + "))
	fmt.Fprintf(&b, "func Case_%s() (int, int, int, int) {\n\tt := newT()\n\tu := newT()\n", name)
	args, dig := "t, u", "0"
	if params != "" {
		fmt.Fprintf(&b, "\ta := %s\n", k.val)
		args += ", a"
		dig = k.dig("a")
	}
	fmt.Fprintf(&b, "\tr := case_%s(%s)\n\treturn r, digest(t), digest(u), %s\n}\n", name, args, dig)
	return b.String()
}

// The aliases to a known place (issue #86): a second name for a place, as
// p := &x, n := t.pt or b := t.sl[i:j], then a write through the alias or
// through the place, something between (a new value of the root or of the
// index, an append to the root), a second write or a call that writes
// through the alias, and a read of the alias, of the place, or of both.
// Each case that go2lean accepts must give the same results in Go and in
// Lean. Go fixes the address when the alias is made, so a new index does
// not move the alias, and a new root or an append can.

// placeSource is one form of alias, and the statements of each use.
type placeSource struct {
	name   string
	params string // after t, u *T
	arg    string // the value of the parameter a in the caller, if any
	dig    string // the digest of a
	pre    string // the statements before the alias
	def    string
	aW     func(v string) string // a write through the alias
	aR     string                // a read through the alias
	rW     func(v string) string // a write to the same memory through the place
	rR     string                // a read of the same memory through the place
	call   func(v string) string // a call that writes through the alias
	mids   map[string]string     // the statements between the two uses
}

func ptrW(x string) func(string) string {
	return func(v string) string { return x + ".x = " + v }
}

var placeSources = []placeSource{
	{name: "addr", pre: "\tx := N{x: 1}\n", def: "p := &x",
		aW: ptrW("p"), aR: "p.x", rW: ptrW("x"), rR: "x.x",
		call: func(v string) string { return "setN(p, " + v + ")" },
		mids: map[string]string{"root": "x = N{x: 5}"}},
	{name: "addrfield", def: "p := &t.n",
		aW: ptrW("p"), aR: "p.x", rW: ptrW("t.n"), rR: "t.n.x",
		call: func(v string) string { return "setN(p, " + v + ")" },
		mids: map[string]string{"root": "t = u", "place": "t.n = N{x: 5}"}},
	{name: "addrelem", pre: "\ti := 0\n", def: "p := &t.ns[i]",
		aW: ptrW("p"), aR: "p.x", rW: ptrW("t.ns[0]"), rR: "t.ns[0].x",
		call: func(v string) string { return "setN(p, " + v + ")" },
		mids: map[string]string{"root": "t.ns = mkN()", "index": "i = 1", "grow": "t.ns = append(t.ns, N{x: 6})",
			"place": "t.ns[0] = N{x: 5}"}},
	{name: "ptrfield", def: "n := t.pt",
		aW: ptrW("n"), aR: "n.x", rW: ptrW("t.pt"), rR: "t.pt.x",
		call: func(v string) string { return "setN(n, " + v + ")" },
		mids: map[string]string{"root": "t = u", "place": "t.pt = &N{x: 5}"}},
	{name: "ptrelem", pre: "\ti := 0\n", def: "n := t.pts[i]",
		aW: ptrW("n"), aR: "n.x", rW: ptrW("t.pts[0]"), rR: "t.pts[0].x",
		call: func(v string) string { return "setN(n, " + v + ")" },
		mids: map[string]string{"root": "t.pts = []*N{&N{x: 5}}", "index": "i = 1",
			"grow": "t.pts = append(t.pts, &N{x: 6})", "place": "t.pts[0] = &N{x: 5}"}},
	{name: "ptrparam", params: ", a *N", arg: "&N{x: 1}", dig: "ptx(a)", def: "n := a",
		aW: ptrW("n"), aR: "n.x", rW: ptrW("a"), rR: "a.x",
		call: func(v string) string { return "setN(n, " + v + ")" },
		mids: map[string]string{"root": "a = &N{x: 5}"}},
	{name: "part", pre: "\ti, j := 0, 2\n", def: "b := t.sl[i:j]",
		aW: func(v string) string { return "b[0] = " + v }, aR: "first(b) + 10*b[len(b)-1]",
		rW: func(v string) string { return "t.sl[0] = " + v }, rR: "t.sl[0] + 10*t.sl[1]",
		call: func(v string) string { return "fill(b, " + v + ")" },
		mids: map[string]string{"root": "t.sl = mk()", "index": "i = 1", "grow": "t.sl = append(t.sl, 6)",
			"place": "t.sl[1] = 5"}},
	{name: "partparam", params: ", a []int", arg: "mk()", dig: "at(a) + 10*at1(a)", pre: "\ti := 1\n", def: "b := a[i:]",
		aW: func(v string) string { return "b[0] = " + v }, aR: "b[0] + 10*len(b)",
		rW: func(v string) string { return "a[1] = " + v }, rR: "a[1]",
		call: func(v string) string { return "fill(b, " + v + ")" },
		mids: map[string]string{"root": "a = mk()", "index": "i = 0", "grow": "a = append(a, 6)", "place": "a[0] = 5"}},
}

func placeCases() []aliasCase {
	var out []aliasCase
	mids := []string{"none", "root", "index", "grow", "place"}
	for _, s := range placeSources {
		for _, u1 := range []string{"none", "alias", "root"} {
			for _, mid := range mids {
				if mid != "none" && s.mids[mid] == "" {
					continue
				}
				for _, u2 := range []string{"none", "alias", "root", "call"} {
					for _, rd := range []string{"alias", "root", "both"} {
						if u1 != "alias" && u2 != "alias" && u2 != "call" && rd == "root" {
							continue // Go: the alias is declared and not used
						}
						name := strings.Join([]string{"ap", s.name, u1, mid, u2, rd}, "_")
						out = append(out, aliasCase{name, placeCaseSrc(name, s, u1, mid, u2, rd)})
					}
				}
			}
		}
	}
	return out
}

func placeCaseSrc(name string, s placeSource, u1, mid, u2, rd string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "package aliasgen\n\nfunc case_%s(t, u *T%s) int {\n", name, s.params)
	b.WriteString(s.pre)
	fmt.Fprintf(&b, "\t%s\n", s.def)
	use := func(u, v string) {
		switch u {
		case "alias":
			fmt.Fprintf(&b, "\t%s\n", s.aW(v))
		case "root":
			fmt.Fprintf(&b, "\t%s\n", s.rW(v))
		case "call":
			fmt.Fprintf(&b, "\t%s\n", s.call(v))
		}
	}
	use(u1, "7")
	if mid != "none" {
		fmt.Fprintf(&b, "\t%s\n", s.mids[mid])
	}
	use(u2, "8")
	switch rd {
	case "alias":
		fmt.Fprintf(&b, "\treturn %s\n}\n\n", s.aR)
	case "root":
		fmt.Fprintf(&b, "\treturn %s\n}\n\n", s.rR)
	default:
		fmt.Fprintf(&b, "\treturn 100*(%s) + %s\n}\n\n", s.aR, s.rR)
	}
	fmt.Fprintf(&b, "func Case_%s() (int, int, int, int) {\n\tt := newT()\n\tu := newT()\n", name)
	args, dig := "t, u", "0"
	if s.params != "" {
		fmt.Fprintf(&b, "\ta := %s\n", s.arg)
		args += ", a"
		dig = s.dig
	}
	fmt.Fprintf(&b, "\tr := case_%s(%s)\n\treturn r, digest(t), digest(u), %s\n}\n", name, args, dig)
	return b.String()
}

// aliasExcluded are the cases that the test does not run, with the reason
// for each. Each one is a known hole with an issue of its own.
var aliasExcluded = map[string]string{}

func writeAliasPkg(t *testing.T, dir string, cases []aliasCase) {
	t.Helper()
	files := map[string]string{
		"go.mod":   "module aliasgen\n\ngo 1.24\n",
		"types.go": aliasTypes + sumTypes + spreadTypes + ffTypes + awTypes + rcTypes,
	}
	for _, c := range cases {
		files["case_"+c.name+".go"] = c.src
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// TestAliasing is the differential test of aliasing (issue #104). The
// cases of summary_test.go call helpers (issue #88).
// aliasShards is the number of files that TestAliasing splits its cases into.
const aliasShards = 4

func TestAliasing(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	cases := append(aliasCases(), placeCases()...)
	cases = append(cases, sumCases()...)
	cases = append(cases, spreadCases()...)
	cases = append(cases, ffCases()...)
	cases = append(cases, awCases()...)
	all := t.TempDir()
	writeAliasPkg(t, all, cases)
	// The cases that go2lean rejects: an error in the file of a case.
	rejected := map[string]bool{}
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
			rejected[name] = true
		}
	}
	var run []aliasCase
	for _, c := range cases {
		if !rejected[c.name] && aliasExcluded[c.name] == "" {
			run = append(run, c)
		}
	}
	t.Logf("%d cases: %d rejected, %d excluded, %d run", len(cases), len(rejected), len(aliasExcluded), len(run))
	if os.Getenv("GO2LEAN_ALIAS_LIST") != "" {
		var acc []string
		for _, c := range run {
			acc = append(acc, c.name)
		}
		sort.Strings(acc)
		t.Logf("accepted:\n%s", strings.Join(acc, "\n"))
	}
	// Each kind has cases that go2lean accepts: the test is not empty.
	for _, k := range aliasKinds {
		n := 0
		for _, c := range run {
			if strings.HasPrefix(c.name, k.name+"_") {
				n++
			}
		}
		if n == 0 {
			t.Errorf("no case of %s is accepted", k.name)
		}
	}
	// Each form of alias has cases that go2lean accepts (issue #86).
	for _, s := range placeSources {
		n, all := 0, 0
		for _, c := range cases {
			if strings.HasPrefix(c.name, "ap_"+s.name+"_") {
				all++
				if !rejected[c.name] {
					n++
				}
			}
		}
		t.Logf("alias %s: %d of %d cases accepted", s.name, n, all)
		if n == 0 {
			t.Errorf("no alias case of %s is accepted", s.name)
		}
	}
	// Each form of argument of a helper has cases that go2lean accepts
	// (issue #88).
	for _, a := range sumArgs {
		n, all := 0, 0
		for _, c := range cases {
			if parts := strings.Split(c.name, "_"); parts[0] == "sm" && parts[2] == a.name {
				all++
				if !rejected[c.name] {
					n++
				}
			}
		}
		t.Logf("summary %s: %d of %d cases accepted", a.name, n, all)
		if n == 0 {
			t.Errorf("no summary case of %s is accepted", a.name)
		}
	}
	// Each form of a = append(a, b...) has cases that go2lean accepts
	// (issue #94).
	for _, s := range spreadSources {
		n, all := 0, 0
		for _, c := range cases {
			if parts := strings.Split(c.name, "_"); parts[0] == "sp" && parts[3] == s.name {
				all++
				if !rejected[c.name] {
					n++
				}
			}
		}
		t.Logf("append of %s: %d of %d cases accepted", s.name, n, all)
		if n == 0 && !s.rejected {
			t.Errorf("no append case of %s is accepted", s.name)
		}
		if n > 0 && s.rejected {
			t.Errorf("%d append cases of %s are accepted, want none", n, s.name)
		}
	}
	// Each body of an append function that appends to its parameter
	// before it returns it has cases that go2lean accepts, and the bodies
	// where Go and the model can differ have none (issue #121).
	for _, b := range awBodies {
		n, all := 0, 0
		for _, c := range cases {
			if parts := strings.Split(c.name, "_"); parts[0] == "aw" && parts[2] == b.name {
				all++
				if !rejected[c.name] {
					n++
				}
			}
		}
		t.Logf("append function %s: %d of %d cases accepted", b.name, n, all)
		if n == 0 && b.accepted {
			t.Errorf("no case of the append function %s is accepted", b.name)
		}
		if n > 0 && b.rejected {
			t.Errorf("%d cases of the append function %s are accepted, want none", n, b.name)
		}
	}
	// Each function value that uses memory of its own has cases in fields
	// that go2lean accepts (issue #91).
	for _, c := range ffCaptures {
		n, all := 0, 0
		for _, cs := range cases {
			if strings.HasPrefix(cs.name, "ff_"+c.name+"_") {
				all++
				if !rejected[cs.name] {
					n++
				}
			}
		}
		t.Logf("function value of %s in a field: %d of %d cases accepted", c.name, n, all)
		if n == 0 && c.late == "" {
			t.Errorf("no case of a function value of %s in a field is accepted", c.name)
		}
	}
	if len(run) == 0 {
		return
	}
	// The cases are independent. One Lean file of all of them elaborates on
	// one core for most of the time of the whole package (issue #352): run
	// them in aliasShards files, each case in exactly one, side by side.
	for i := 0; i < aliasShards; i++ {
		var part []aliasCase
		for j := i; j < len(run); j += aliasShards {
			part = append(part, run[j])
		}
		if len(part) == 0 {
			continue
		}
		t.Run(fmt.Sprintf("shard%d", i), func(t *testing.T) {
			t.Parallel()
			dir := t.TempDir()
			writeAliasPkg(t, dir, part)
			rep, err := Run(dir, Options{LeanDir: lean, Cases: 1, Seed: 1})
			if err != nil {
				t.Fatal(err)
			}
			// The helpers of types.go with int parameters are called too.
			if rep.Calls < len(part) {
				t.Errorf("%d calls, want %d or more", rep.Calls, len(part))
			}
			for _, m := range rep.Mismatches {
				name := strings.TrimSuffix(strings.TrimPrefix(m.Call, "Case_"), "()")
				for _, c := range part {
					if c.name == name {
						t.Errorf("%s: Go %s, Lean %s\n%s", m.Call, m.Go, m.Lean, c.src)
					}
				}
			}
		})
	}
}
