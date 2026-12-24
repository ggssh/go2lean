package translate

import (
	"go/types"
	"sort"
	"strconv"
	"strings"
)

// The names of a body that can share memory (issue #913).
//
// The checks of shared.go, localcopy.go and copyshare.go follow a copy from
// the place that it was copied from. They do not see two names whose memory
// comes from a third one: the two results of a call that returns s, s, the
// two fields of P{s, s}, or a and b after a, b := s, s. This check does: it
// runs the body on an abstract state, the set of the pairs of places that
// can hold the same slice, map or pointer. pairflow.go gives the state
// after each statement, and rejects a write to the memory of a pair when the
// other name can be read after it.
//
// A place is a variable and the steps from it: ".f" a field, "*" the value
// that a pointer points to, "s[k]" an element of a slice or a map, "a[k]" an
// element of an array, "k[]" the keys of a map, and "#i" the result i of a
// call. The index k is empty if it is not known, a constant, "@n" for the
// index of this pass of the loop n, and "<n" for the index of an earlier
// pass: two passes of a loop over the elements of a slice read different
// elements.

// sharePlace is a place: a variable, and the steps from it.
type sharePlace struct {
	v    *types.Var
	path []string
}

func (p sharePlace) at(steps ...string) sharePlace {
	return sharePlace{p.v, joinPath(p.path, steps)}
}

func joinPath(a, b []string) []string {
	return append(append(make([]string, 0, len(a)+len(b)), a...), b...)
}

// sharePair: the values at the places a and b can hold the same slices, maps
// and pointers.
//
// exact: the values are equal, so the memory of a.f is the memory of b.f and
// not that of b.g. If it is not exact, any memory behind a can be any memory
// behind b.
//
// cell: a and b are the same variable, not two values (a is *p after
// p := &b), so a write to a itself is seen through b too.
//
// param: the memory is in values whose type is a type parameter, which can
// be a type that holds none.
//
// aLong, bLong: the slice at a (at b) can be longer than the one at the
// other place, and see what an append to that one writes.
type sharePair struct {
	a, b         sharePlace
	exact, cell  bool
	param        bool
	aLong, bLong bool
}

func (p sharePair) flip() sharePair {
	return sharePair{a: p.b, b: p.a, exact: p.exact, cell: p.cell, param: p.param, aLong: p.bLong, bLong: p.aLong}
}

// The bounds of the state. A place with more steps is cut (and the pair is
// not exact), and a state with more pairs loses its last steps.
const (
	maxShareSteps = 6
	maxSharePairs = 1500
)

func (p sharePair) cut(n int) sharePair {
	if len(p.a.path) > n {
		p.a.path, p.exact = p.a.path[:n], false
	}
	if len(p.b.path) > n {
		p.b.path, p.exact = p.b.path[:n], false
	}
	return p
}

// shareState is a set of pairs, or nil for a point that is not reached.
type shareState map[string]sharePair

// shareIDs numbers the variables, for the keys of the pairs. steps is the
// most steps of a place: it only goes down (bound), so a loop that makes too
// many pairs still comes to an end.
type shareIDs struct {
	num   map[*types.Var]int
	steps int
}

func newShareIDs() *shareIDs {
	return &shareIDs{num: map[*types.Var]int{}, steps: maxShareSteps}
}

func (ids *shareIDs) key(p sharePlace) string {
	n, ok := ids.num[p.v]
	if !ok {
		n = len(ids.num)
		ids.num[p.v] = n
	}
	return strconv.Itoa(n) + "\x00" + strings.Join(p.path, "\x00")
}

// add adds the pair p. It tells whether the state changed.
func (s shareState) add(ids *shareIDs, p sharePair) bool {
	p = p.cut(ids.steps)
	ka, kb := ids.key(p.a), ids.key(p.b)
	if ka > kb {
		p, ka, kb = p.flip(), kb, ka
	}
	k := ka + "\x00\x00" + kb
	old, ok := s[k]
	if ok {
		p.exact = p.exact && old.exact
		p.cell = p.cell || old.cell
		p.param = p.param && old.param
		p.aLong = p.aLong || old.aLong
		p.bLong = p.bLong || old.bLong
		if p.exact == old.exact && p.cell == old.cell && p.param == old.param && p.aLong == old.aLong && p.bLong == old.bLong {
			return false
		}
	}
	s[k] = p
	return true
}

func (s shareState) clone() shareState {
	if s == nil {
		return nil
	}
	out := make(shareState, len(s))
	for k, p := range s {
		out[k] = p
	}
	return out
}

// join adds the pairs of o to s, and gives the result.
func (s shareState) join(ids *shareIDs, o shareState) (shareState, bool) {
	if o == nil {
		return s, false
	}
	if s == nil {
		return o.clone(), true
	}
	changed := false
	for _, p := range o.sorted() { // the order numbers the variables
		if s.add(ids, p) {
			changed = true
		}
	}
	return s, changed
}

// bound cuts the places of a state that has too many pairs, and those of
// the pairs that come after it. least is the fewest steps of a place.
func (s shareState) bound(ids *shareIDs, least int) shareState {
	for len(s) > maxSharePairs && ids.steps > least {
		ids.steps--
		out := shareState{}
		for _, p := range s.sorted() {
			out.add(ids, p)
		}
		s = out
	}
	return s
}

// sorted gives the pairs in a fixed order.
func (s shareState) sorted() []sharePair {
	keys := make([]string, 0, len(s))
	for k := range s {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]sharePair, len(keys))
	for i, k := range keys {
		out[i] = s[k]
	}
	return out
}

// filter keeps the pairs that keep accepts.
func (s shareState) filter(keep func(sharePair) bool) shareState {
	out := make(shareState, len(s))
	for k, p := range s {
		if keep(p) {
			out[k] = p
		}
	}
	return out
}

// isRefStep: the step goes through a pointer, a slice or a map.
func isRefStep(s string) bool {
	return s == "*" || strings.HasPrefix(s, "s[") || s == "k[]"
}

// isIndexStep: the step is an element whose index is not a constant, so an
// assignment to it leaves the other elements.
func isIndexStep(s string) bool {
	return strings.HasPrefix(s, "s[") || strings.HasPrefix(s, "a[") || s == "k[]"
}

// refSteps counts the steps through a pointer, a slice or a map, as levels.
func refSteps(path []string) int {
	n := 0
	for _, s := range path {
		if isRefStep(s) {
			n++
		}
	}
	return n
}

// sameStep tells whether two steps can give the same place.
func sameStep(a, b string) bool {
	if a == b {
		return true
	}
	if !isIndexStep(a) || !isIndexStep(b) || a[0] != b[0] || a[0] == 'k' {
		return false
	}
	ia, ib := a[2:len(a)-1], b[2:len(b)-1]
	if ia == "" || ib == "" {
		return true
	}
	la, lb := ia[0] == '@' || ia[0] == '<', ib[0] == '@' || ib[0] == '<'
	switch {
	case !la && !lb:
		return false // two constants
	case la && lb && ia[1:] == ib[1:]:
		return false // this pass and an earlier one (a == b is above)
	}
	return true
}

// comparable tells whether one of the paths is a prefix of the other: the
// places can hold the same memory.
func comparablePaths(a, b []string) bool {
	for i := 0; i < len(a) && i < len(b); i++ {
		if !sameStep(a[i], b[i]) {
			return false
		}
	}
	return true
}

// meets gives the places that can hold the memory of p through the pairs of
// s: for each pair of a place x that is above or below p with a place y, the
// part of p that is shared (empty if all of it) and the place in y.
type shareMeet struct {
	rest []string // the steps after p where the pair starts
	y    sharePlace
	pair sharePair // with the place of p in a
}

func (s shareState) meets(p sharePlace) []shareMeet {
	var out []shareMeet
	try := func(r sharePair) {
		if r.a.v != p.v || !comparablePaths(r.a.path, p.path) {
			return
		}
		if len(r.a.path) >= len(p.path) {
			out = append(out, shareMeet{rest: r.a.path[len(p.path):], y: r.b, pair: r})
			return
		}
		y := r.b
		if r.exact {
			y = y.at(p.path[len(r.a.path):]...)
			// Past the first step through a reference, the memory is the
			// same variable.
			if refSteps(p.path[len(r.a.path):]) > 0 {
				r.cell = true
			}
			r.aLong, r.bLong = false, false
		}
		out = append(out, shareMeet{y: y, pair: r})
	}
	for _, r := range s.sorted() {
		try(r)
		try(r.flip())
	}
	return out
}

// shareLeaf is a part of a value: at dst in the value is a copy of the place
// src.
type shareLeaf struct {
	dst   []string
	src   sharePlace
	exact bool
	cell  bool // the part is src itself, not a copy (the value is &src)
	// dstLong, srcLong: as aLong and bLong.
	dstLong, srcLong bool
	// group: two leaves with the same group, not 0, come from one argument
	// of a call, whose summary says what they share.
	group int
	// old: src is the memory that the place had before a call that writes
	// it: the new value of the place does not share it.
	old  bool
	text string // the text of src, if it is an expression
}

// shareVal is what a value shares: its parts that are copies of places, and
// the pairs of its parts that share memory with each other.
type shareVal struct {
	leaves []shareLeaf
	rels   []sharePair // with the paths in the value, and no variable
}

func (v shareVal) under(steps ...string) shareVal {
	var out shareVal
	for _, l := range v.leaves {
		l.dst = joinPath(steps, l.dst)
		out.leaves = append(out.leaves, l)
	}
	for _, r := range v.rels {
		r.a, r.b = sharePlace{nil, joinPath(steps, r.a.path)}, sharePlace{nil, joinPath(steps, r.b.path)}
		out.rels = append(out.rels, r)
	}
	return out
}

func (v *shareVal) add(o shareVal) {
	v.leaves = append(v.leaves, o.leaves...)
	v.rels = append(v.rels, o.rels...)
}

// part gives the value at the steps path of v.
func (v shareVal) part(path ...string) shareVal {
	if len(path) == 0 {
		return v
	}
	var out shareVal
	for _, l := range v.leaves {
		if !comparablePaths(l.dst, path) {
			continue
		}
		if len(l.dst) >= len(path) {
			l.dst = l.dst[len(path):]
		} else {
			rest := path[len(l.dst):]
			if l.exact {
				l.src = l.src.at(rest...)
				if refSteps(rest) > 0 {
					l.cell = true
				}
				l.dstLong, l.srcLong = false, false
			}
			l.dst, l.text = nil, ""
		}
		out.leaves = append(out.leaves, l)
	}
	for _, r := range v.rels {
		if !comparablePaths(r.a.path, path) || !comparablePaths(r.b.path, path) {
			continue
		}
		cut := func(p sharePlace) sharePlace {
			if len(p.path) >= len(path) {
				return sharePlace{nil, p.path[len(path):]}
			}
			r.exact = false
			return sharePlace{}
		}
		r.a, r.b = cut(r.a), cut(r.b)
		out.rels = append(out.rels, r)
	}
	return out
}

// copied is the value after a copy: its parts are no longer the places
// themselves above the first step through a reference.
func (v shareVal) copied() shareVal {
	var out shareVal
	for _, l := range v.leaves {
		if refSteps(l.dst) == 0 {
			l.cell = false
		}
		out.leaves = append(out.leaves, l)
	}
	for _, r := range v.rels {
		if refSteps(r.a.path) == 0 || refSteps(r.b.path) == 0 {
			r.cell = false
		}
		out.rels = append(out.rels, r)
	}
	return out
}

// shares gives the pairs of the parts of v that share memory in the state s.
func (s shareState) shares(v shareVal) []sharePair {
	out := append([]sharePair{}, v.rels...)
	add := func(a, b []string, r sharePair) {
		r.a, r.b = sharePlace{nil, a}, sharePlace{nil, b}
		out = append(out, r)
	}
	for i, x := range v.leaves {
		// direct: two parts are copies of one place, or of a place and a
		// part of it.
		for _, y := range v.leaves[:i] {
			if x.src.v != y.src.v || x.group != 0 && x.group == y.group || x.old != y.old || !comparablePaths(x.src.path, y.src.path) {
				continue
			}
			a, b := x, y
			if len(a.src.path) > len(b.src.path) {
				a, b = b, a
			}
			r := sharePair{exact: a.exact && b.exact, aLong: a.dstLong || b.srcLong, bLong: b.dstLong || a.srcLong}
			da := a.dst
			if rest := b.src.path[len(a.src.path):]; a.exact {
				da = joinPath(da, rest)
				if refSteps(rest) > 0 && b.cell {
					r.cell = true
				}
			}
			r.cell = r.cell || a.cell && b.cell
			add(da, b.dst, r)
		}
		// Through a pair of the state.
		for _, m := range s.meets(x.src) {
			for j, y := range v.leaves[:i+1] {
				if y.src.v != m.y.v || !comparablePaths(y.src.path, m.y.path) {
					continue
				}
				if j == i && m.pair.exact && len(m.rest) == 0 && len(m.y.path) <= len(y.src.path) && len(m.pair.a.path) <= len(x.src.path) {
					// Two parts of one place, both not smaller than it: the
					// value has one of them only.
					if comparablePaths(m.y.path, m.pair.a.path) {
						continue
					}
				}
				da, db := x.dst, y.dst
				r := sharePair{exact: m.pair.exact && x.exact && y.exact, cell: m.pair.cell, param: m.pair.param,
					aLong: m.pair.aLong || x.dstLong || y.srcLong, bLong: m.pair.bLong || y.dstLong || x.srcLong}
				if x.exact {
					da = joinPath(da, m.rest)
				}
				switch {
				case len(m.y.path) >= len(y.src.path):
					if y.exact {
						db = joinPath(db, m.y.path[len(y.src.path):])
					}
				case r.exact:
					da = joinPath(da, y.src.path[len(m.y.path):])
				}
				add(da, db, r)
			}
		}
	}
	return out
}
