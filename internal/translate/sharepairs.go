package translate

import (
	"go/types"
	"maps"
	"slices"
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
	// known is the numbered place, if this one comes from a table.
	known *idPlace
}

func (p sharePlace) at(steps ...string) sharePlace {
	if len(steps) == 0 {
		return p
	}
	return sharePlace{v: p.v, path: joinPath(p.path, steps)}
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
		p.a.path, p.a.known, p.exact = p.a.path[:n], nil, false
	}
	if len(p.b.path) > n {
		p.b.path, p.b.known, p.exact = p.b.path[:n], nil, false
	}
	return p
}

// shareState is a set of pairs, or nil for a point that is not reached.
//
// A body has a state of up to maxSharePairs pairs after each statement, and an
// assignment changes few of them. So the pairs are shared between states: a
// shareNode does not change once it is in a table, and a clone copies the
// table only when one of the two states changes (own).
type shareState = *shareSet

type shareSet struct {
	tab *shareTable
}

type shareTable struct {
	nodes map[shareKey]*shareNode
	refs  int // the states that have this table; it changes only if there is one
	// deep is at least the steps of the longest place of a pair of nodes.
	deep int
	// order is the result of sorted, and look has the results of meets, both
	// for the nodes as they are now, or nil.
	order []sharePair
	look  *shareLookup
}

// shareKey is the two places of a pair.
type shareKey struct{ a, b *idPlace }

// shareNode is a pair in a table. The texts of its places give the order of
// the pairs.
type shareNode struct {
	pair sharePair
	key  shareKey
}

func (n *shareNode) less(m *shareNode) int {
	if n.key.a != m.key.a {
		if c := strings.Compare(n.key.a.text, m.key.a.text); c != 0 {
			return c
		}
	}
	return strings.Compare(n.key.b.text, m.key.b.text)
}

func newShareState() shareState {
	return &shareSet{&shareTable{nodes: map[shareKey]*shareNode{}, refs: 1}}
}

// shareIDs numbers the variables, for the order of the pairs, and keeps one
// idPlace for each place. steps is the most steps of a place: it only goes
// down (bound), so a loop that makes too many pairs still comes to an end.
type shareIDs struct {
	vars  map[*types.Var]*idPlace
	steps int
}

// idPlace is a place of a shareIDs: the number of its variable and the steps
// are its text.
type idPlace struct {
	ids   *shareIDs
	place sharePlace
	text  string
	next  map[string]*idPlace // the places one step from it
}

func newShareIDs() *shareIDs {
	return &shareIDs{vars: map[*types.Var]*idPlace{}, steps: maxShareSteps}
}

// id gives the idPlace of a place.
func (ids *shareIDs) id(p sharePlace) *idPlace {
	if p.known != nil && p.known.ids == ids {
		return p.known
	}
	at := ids.vars[p.v]
	if at == nil {
		at = &idPlace{ids: ids, place: sharePlace{v: p.v}, text: strconv.Itoa(len(ids.vars))}
		at.place.known = at
		ids.vars[p.v] = at
	}
	return ids.walk(at, p.path)
}

// walk gives the idPlace at these steps from at.
func (ids *shareIDs) walk(at *idPlace, steps []string) *idPlace {
	for _, s := range steps {
		to := at.next[s]
		if to == nil {
			to = &idPlace{ids: ids, place: at.place.at(s), text: at.text + "\x00" + s}
			to.place.known = to
			if at.next == nil {
				at.next = map[string]*idPlace{}
			}
			at.next[s] = to
		}
		at = to
	}
	return at
}

// find gives the idPlace of a place, or nil if it has none yet.
func (ids *shareIDs) find(p sharePlace) *idPlace {
	at := ids.vars[p.v]
	for _, s := range p.path {
		if at == nil {
			return nil
		}
		at = at.next[s]
	}
	return at
}

// own makes the table of s one that no other state has, and that can change.
func (s shareState) own() *shareTable {
	if s.tab.refs > 1 {
		s.tab.refs--
		s.tab = &shareTable{nodes: maps.Clone(s.tab.nodes), refs: 1, deep: s.tab.deep}
	}
	s.tab.order, s.tab.look = nil, nil
	return s.tab
}

// add adds the pair p. It tells whether the state changed.
func (s shareState) add(ids *shareIDs, p sharePair) bool {
	p = p.cut(ids.steps)
	a, b := ids.id(p.a), ids.id(p.b)
	if a != b && a.text > b.text {
		p, a, b = p.flip(), b, a
	}
	p.a, p.b = a.place, b.place
	return s.put(shareKey{a, b}, p, nil)
}

// addNode is add for a pair that is in a table.
func (s shareState) addNode(ids *shareIDs, n *shareNode) bool {
	if n.key.a.ids != ids || len(n.pair.a.path) > ids.steps || len(n.pair.b.path) > ids.steps {
		return s.add(ids, n.pair)
	}
	return s.put(n.key, n.pair, n)
}

// put adds the pair p with the key k. n is its node, or nil.
func (s shareState) put(k shareKey, p sharePair, n *shareNode) bool {
	if old := s.tab.nodes[k]; old != nil {
		if old == n || old.pair.has(p) {
			return false
		}
		q := p.merge(old.pair)
		if !p.has(q) {
			n = nil
		}
		p = q
	}
	if n == nil {
		n = &shareNode{p, k}
	}
	tab := s.own()
	tab.nodes[k] = n
	tab.deep = max(tab.deep, len(p.a.path), len(p.b.path))
	return true
}

// hasPair tells whether add of p would not change s.
func (s shareState) hasPair(ids *shareIDs, p sharePair) bool {
	a, b := p.a.known, p.b.known
	if a == nil || b == nil || a.ids != ids || b.ids != ids || len(p.a.path) > ids.steps || len(p.b.path) > ids.steps {
		return false
	}
	old := s.tab.nodes[shareKey{a, b}]
	if old == nil {
		p = p.flip()
		old = s.tab.nodes[shareKey{b, a}]
	}
	return old != nil && old.pair.has(p)
}

// merge gives the pair for p or o, two pairs of the same places.
func (p sharePair) merge(o sharePair) sharePair {
	p.exact = p.exact && o.exact
	p.cell = p.cell || o.cell
	p.param = p.param && o.param
	p.aLong = p.aLong || o.aLong
	p.bLong = p.bLong || o.bLong
	return p
}

// has tells whether merge with o, a pair of the same places, does not change p.
func (p *sharePair) has(o sharePair) bool {
	return (o.exact || !p.exact) && (p.cell || !o.cell) && (o.param || !p.param) && (p.aLong || !o.aLong) && (p.bLong || !o.bLong)
}

func (s shareState) clone() shareState {
	if s == nil {
		return nil
	}
	s.tab.refs++
	return &shareSet{s.tab}
}

// join adds the pairs of o to s, and gives the result.
func (s shareState) join(ids *shareIDs, o shareState) (shareState, bool) {
	if o == nil {
		return s, false
	}
	if s == nil {
		return o.clone(), true
	}
	if s.tab == o.tab && s.tab.deep <= ids.steps {
		return s, false
	}
	changed := false
	add := func(n *shareNode) { changed = s.addNode(ids, n) || changed }
	// The order numbers the variables that ids does not have yet: only those
	// of the pairs of another numbering.
	var other []*shareNode
	from := o.tab
	from.refs++ // s can have the same table
	for _, n := range from.nodes {
		if n.key.a.ids == ids {
			add(n)
		} else {
			other = append(other, n)
		}
	}
	slices.SortFunc(other, (*shareNode).less)
	for _, n := range other {
		add(n)
	}
	from.refs--
	return s, changed
}

func (s shareState) size() int {
	if s == nil {
		return 0
	}
	return len(s.tab.nodes)
}

// bound cuts the places of a state that has too many pairs, and those of
// the pairs that come after it. least is the fewest steps of a place.
func (s shareState) bound(ids *shareIDs, least int) shareState {
	for s.size() > maxSharePairs && ids.steps > least {
		ids.steps--
		if s.tab.deep <= ids.steps {
			continue
		}
		out := newShareState()
		for _, n := range s.tab.nodes {
			out.addNode(ids, n)
		}
		s = out
	}
	return s
}

// sorted gives the pairs in a fixed order. The caller does not change the
// result.
func (s shareState) sorted() []sharePair {
	if s == nil {
		return nil
	}
	if s.tab.order == nil && len(s.tab.nodes) > 0 {
		s.tab.order = s.sortedIf(func(*sharePair) bool { return true })
	}
	return s.tab.order
}

// sortedIf gives the pairs that keep accepts, in the order of sorted.
func (s shareState) sortedIf(keep func(*sharePair) bool) []sharePair {
	if s == nil {
		return nil
	}
	var nodes []*shareNode
	for _, n := range s.tab.nodes {
		if keep(&n.pair) {
			nodes = append(nodes, n)
		}
	}
	slices.SortFunc(nodes, (*shareNode).less)
	out := make([]sharePair, len(nodes))
	for i, n := range nodes {
		out[i] = n.pair
	}
	return out
}

// sortedOf gives the pairs with a place of the variable v, in the order of
// sorted.
func (s shareState) sortedOf(v *types.Var) []sharePair {
	return s.sortedIf(func(p *sharePair) bool { return p.a.v == v || p.b.v == v })
}

// filter keeps the pairs that keep accepts.
func (s shareState) filter(keep func(sharePair) bool) shareState {
	return s.replace(nil, func(p sharePair) ([]sharePair, bool) { return nil, keep(p) })
}

// replace gives the state with other pairs in place of some: with gives for
// each pair whether it stays, and if not the pairs in place of it. A pair that
// stays is cut as add does, unless ids is nil.
func (s shareState) replace(ids *shareIDs, with func(sharePair) ([]sharePair, bool)) shareState {
	out := s.clone()
	deep := ids != nil && s.tab.deep > ids.steps
	var gone []*shareNode
	var news []sharePair
	for _, n := range s.tab.nodes {
		ps, stays := with(n.pair)
		if stays && deep && (len(n.pair.a.path) > ids.steps || len(n.pair.b.path) > ids.steps) {
			ps, stays = []sharePair{n.pair}, false
		}
		if !stays {
			gone = append(gone, n)
			news = append(news, ps...)
		}
	}
	if len(gone) > 0 {
		tab := out.own()
		for _, n := range gone {
			delete(tab.nodes, n.key)
		}
	}
	for _, p := range news {
		out.add(ids, p)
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
	return meetsIn(s.sortedOf(p.v), p)
}

// shareLookup keeps the results of meets for the places of the pairs in a
// table.
type shareLookup struct {
	s     shareState
	ids   *shareIDs // its own numbers
	pairs map[*types.Var][]sharePair
	meets map[*idPlace][]shareMeet
}

func (s shareState) lookup() *shareLookup {
	if s.tab.look == nil {
		s.tab.look = &shareLookup{&shareSet{s.tab}, newShareIDs(), map[*types.Var][]sharePair{}, map[*idPlace][]shareMeet{}}
	}
	return s.tab.look
}

func (l *shareLookup) of(p sharePlace) []shareMeet {
	id := p.known // the number of the place in the table, if it has one
	if id == nil {
		id = l.ids.id(p)
	}
	ms, ok := l.meets[id]
	if !ok {
		pairs, ok := l.pairs[p.v]
		if !ok {
			pairs = l.s.sortedOf(p.v)
			l.pairs[p.v] = pairs
		}
		ms = meetsIn(pairs, p)
		l.meets[id] = ms
	}
	return ms
}

// meetsIn is meets for the pairs with a place of the variable of p.
func meetsIn(pairs []sharePair, p sharePlace) []shareMeet {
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
	for _, r := range pairs {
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
		r.a, r.b = sharePlace{path: joinPath(steps, r.a.path)}, sharePlace{path: joinPath(steps, r.b.path)}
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
				return sharePlace{path: p.path[len(path):]}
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

// leafKind is what the pairs of a leaf through the state depend on: two leaves
// with one leafKind give the same pairs.
type leafKind struct {
	src, dst                *idPlace
	exact, dstLong, srcLong bool
}

// shares calls emit for the pairs of the parts of v that share memory in the
// state of look. It leaves out pairs that it gave before.
//
// A value can have hundreds of leaves that are equal but for the calls that
// they come from (one for each implementation of an interface method), so the
// leaves of one kind are followed one time.
func (look *shareLookup) shares(v shareVal, emit func(sharePair)) {
	for _, r := range v.rels {
		emit(r)
	}
	// given are the pairs that emit got.
	given := map[shareKey]*sharePair{}
	add := func(a, b *idPlace, r sharePair) {
		k := shareKey{a, b}
		if old := given[k]; old != nil {
			if old.has(r) {
				return
			}
			*old = r.merge(*old)
		} else {
			old := r
			given[k] = &old
		}
		r.a.path, r.b.path = a.place.path, b.place.path
		emit(r)
	}
	type kindLeaves struct {
		leaf shareLeaf
		dst  *idPlace
		n    int // the leaves of this kind so far
		done int // the kinds that a leaf of this kind was paired with
		self bool
	}
	var kinds []*kindLeaves
	byKind := map[leafKind]*kindLeaves{}
	// byVar has the kinds of each variable, by the place of their leaves.
	type placeKinds struct {
		path  []string
		kinds []int // the indexes, which go up
	}
	byVar := map[*types.Var][]*placeKinds{}
	byPlace := map[*idPlace]*placeKinds{}
	// direct are the leaves that differ in more than the text, by variable.
	type directKind struct {
		leafKind
		cell, old bool
		group     int
	}
	direct := map[*types.Var][]*shareLeaf{}
	seen := map[directKind]int{}
	var found []int
	for i := range v.leaves {
		x := v.leaves[i]
		key := leafKind{look.ids.id(sharePlace{v: x.src.v, path: x.src.path}), look.ids.id(sharePlace{path: x.dst}), x.exact, x.dstLong, x.srcLong}
		// direct: two parts are copies of one place, or of a place and a
		// part of it.
		dk := directKind{key, x.cell, x.old, x.group}
		seen[dk]++
		var with []*shareLeaf
		switch seen[dk] {
		case 1:
			with = direct[x.src.v]
			direct[x.src.v] = append(with, &v.leaves[i])
		case 2:
			// The pairs with the other leaves are those of the first one.
			with = []*shareLeaf{&x}
		}
		for _, y := range with {
			if x.group != 0 && x.group == y.group || x.old != y.old || !comparablePaths(x.src.path, y.src.path) {
				continue
			}
			a, b := &x, y
			if len(a.src.path) > len(b.src.path) {
				a, b = b, a
			}
			r := sharePair{exact: a.exact && b.exact, aLong: a.dstLong || b.srcLong, bLong: b.dstLong || a.srcLong}
			da := look.ids.id(sharePlace{path: a.dst})
			if rest := b.src.path[len(a.src.path):]; a.exact && len(rest) > 0 {
				da = look.ids.walk(da, rest)
				if refSteps(rest) > 0 && b.cell {
					r.cell = true
				}
			}
			r.cell = r.cell || a.cell && b.cell
			add(da, look.ids.id(sharePlace{path: b.dst}), r)
		}
		// Through a pair of the state.
		k := byKind[key]
		if k == nil {
			k = &kindLeaves{leaf: x, dst: key.dst}
			byKind[key] = k
			at := byPlace[key.src]
			if at == nil {
				at = &placeKinds{path: x.src.path}
				byPlace[key.src] = at
				byVar[x.src.v] = append(byVar[x.src.v], at)
			}
			at.kinds = append(at.kinds, len(kinds))
			kinds = append(kinds, k)
		}
		k.n++
		done, self := k.done, k.self
		k.done, k.self = len(kinds), k.n > 1
		if done == len(kinds) && self == k.self {
			continue
		}
		for _, m := range look.of(x.src) {
			at := k.dst
			if x.exact {
				at = look.ids.walk(at, m.rest)
			}
			found = found[:0]
			for _, p := range byVar[m.y.v] {
				if last := p.kinds[len(p.kinds)-1]; last < done && self == k.self || !comparablePaths(p.path, m.y.path) {
					continue
				}
				for _, j := range p.kinds {
					if j >= done || kinds[j] == k && k.self && !self {
						found = append(found, j)
					}
				}
			}
			slices.Sort(found)
			for _, j := range found {
				y := &kinds[j].leaf
				same := kinds[j] == k
				if same && !k.self && m.pair.exact && len(m.rest) == 0 && len(m.y.path) <= len(y.src.path) && len(m.pair.a.path) <= len(x.src.path) {
					// Two parts of one place, both not smaller than it: the
					// value has one of them only.
					if comparablePaths(m.y.path, m.pair.a.path) {
						continue
					}
				}
				da, db := at, kinds[j].dst
				r := sharePair{exact: m.pair.exact && x.exact && y.exact, cell: m.pair.cell, param: m.pair.param,
					aLong: m.pair.aLong || x.dstLong || y.srcLong, bLong: m.pair.bLong || y.dstLong || x.srcLong}
				switch {
				case len(m.y.path) >= len(y.src.path):
					if y.exact {
						db = look.ids.walk(db, m.y.path[len(y.src.path):])
					}
				case r.exact:
					da = look.ids.walk(da, y.src.path[len(m.y.path):])
				}
				add(da, db, r)
			}
		}
	}
}
