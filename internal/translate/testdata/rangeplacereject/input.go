package rangeplacereject

type Entry struct {
	Data map[string]int
}

// A write of an entry of the map of the loop.
func Double() Entry {
	e := Entry{Data: map[string]int{"a": 1}}
	for k, v := range e.Data {
		e.Data[k] = 2 * v
	}
	return e
}

// A delete of an entry of the map of the loop.
func Drop() Entry {
	e := Entry{Data: map[string]int{"a": 1}}
	for k := range e.Data {
		delete(e.Data, k)
	}
	return e
}

// A write through a pointer to the struct.
func DoubleP(e *Entry) {
	for k, v := range e.Data {
		e.Data[k] = 2 * v
	}
}

// A write by a call.
func set(m map[string]int, k string) { m[k] = 0 }

func Zero(e Entry) {
	for k := range e.Data {
		set(e.Data, k)
	}
}
