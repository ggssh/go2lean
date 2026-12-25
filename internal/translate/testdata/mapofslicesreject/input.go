// Package mapofslicesreject has maps of slices and maps of maps (claim #987)
// with two names for one slice or map, where a write through one name is seen
// through the other.
package mapofslicesreject

func two() map[string][]int { return map[string][]int{"a": {1, 2}, "b": {3}} }

func Copy() int {
	m := two()
	x := m["a"]
	x[0] = 7
	return m["a"][0]
}

func Place() int {
	m := two()
	x := m["a"]
	m["a"][0] = 7
	return x[0]
}

func AnyKey(j, k string) int {
	m := two()
	x := m[j]
	m[k][0] = 7
	return x[0]
}

func Entry() int {
	m := two()
	m["b"] = m["a"]
	m["b"][0] = 7
	return m["a"][0]
}

func Store() int {
	m := two()
	s := []int{4}
	m["b"] = s
	s[0] = 7
	return m["b"][0]
}

func Range() int {
	m := two()
	//lean:invariant true
	for _, v := range m {
		v[0] = 9
	}
	return m["a"][0]
}

func Param(m map[string][]int, s []int) { m["z"] = s }

func get(m map[string][]int) []int { return m["a"] }

func Result() int {
	m := two()
	s := get(m)
	s[0] = 5
	return m["a"][0]
}

func shared() (map[string][]int, []int) {
	x := []int{1, 2}
	return map[string][]int{"a": x, "b": {3}}, x
}

func Pair() int {
	m, x := shared()
	m["a"][0] = 5
	return x[0]
}

func PairPart() int {
	m, x := shared()
	m["a"][1:][0] = 5
	return x[1]
}

// Swap: the check of pairs does not follow a swap.
func Swap() int {
	m, x := shared()
	m["a"], m["b"] = m["b"], m["a"]
	m["b"][0] = 5
	return x[0]
}

func Append() int {
	m := two()
	m["x"] = append(m["a"], 7)
	m["y"] = append(m["a"], 8)
	return m["x"][2]
}

// Argument: the model would write the slice back and add the entry.
func Argument() int {
	m := two()
	set(m["z"])
	return len(m)
}

func set(s []int) {
	//lean:invariant true
	for i := range s {
		s[i] = 1
	}
}

type gens map[string]map[string]int

func (g gens) record(task string, parents map[string]int) { g[task] = parents }

func Inner() int {
	m := gens{"a": {"x": 1}}
	in := m["a"]
	in["x"] = 2
	return m["a"]["x"]
}

func InnerDelete() int {
	m := gens{"a": {"x": 1}}
	in := m["a"]
	delete(m["a"], "x")
	return len(in)
}
