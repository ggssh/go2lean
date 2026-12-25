// Package deleteentry has delete of a map in an entry of another map (issue
// #1002). If there is no such entry, Go does nothing: the model must not add
// the entry.
package deleteentry

type set struct{ m map[string]int }

func Missing() int {
	m := map[string]set{"a": {m: map[string]int{"x": 1}}}
	delete(m["b"].m, "x")
	return len(m)
}

func NoKey() int {
	m := map[string]set{"a": {m: map[string]int{"x": 1}}}
	delete(m["a"].m, "y")
	return len(m)*10 + len(m["a"].m)
}

func Present() int {
	m := map[string]set{"a": {m: map[string]int{"x": 1, "y": 2}}}
	delete(m["a"].m, "x")
	return len(m)*10 + len(m["a"].m)
}

type inner struct{ rows []map[string]set }

// del deletes through a field, an element and an entry.
func (o *inner) del(i int, j, k string) { delete(o.rows[i][j].m, k) }

func Deep() int {
	o := &inner{rows: []map[string]set{{}, {"a": {m: map[string]int{"x": 1}}}}}
	o.del(0, "a", "x")
	o.del(1, "b", "x")
	o.del(1, "a", "x")
	return len(o.rows[0])*100 + len(o.rows[1])*10 + len(o.rows[1]["a"].m)
}

func Loop() int {
	m := map[string]set{"a": {m: map[string]int{"x": 1}}}
	n := 0
	//lean:invariant true
	for _, k := range []string{"a", "b", "c"} {
		delete(m[k].m, "x")
		n += len(m)
	}
	return n
}

type pair struct{ sides [2]map[string]int }

// Side deletes from an element of an array in an entry.
func Side() int {
	m := map[string]pair{"a": {sides: [2]map[string]int{{"x": 1}, {"x": 2}}}}
	delete(m["b"].sides[1], "x")
	delete(m["a"].sides[1], "x")
	return len(m)*100 + len(m["a"].sides[0])*10 + len(m["a"].sides[1])
}
