package rangeplace

type Entry struct {
	Data map[string]int
	Name string
}

// Sum ranges over a map field.
//
//lean:ensures true
func Sum(e Entry) int {
	n := 0
	for _, v := range e.Data {
		n += v
	}
	return n
}

// Count ranges over the runes of a field and of a part of a string.
//
//lean:ensures true
func Count(e Entry, ks []string) int {
	n := 0
	for range e.Name {
		n++
	}
	for range e.Name[1:] {
		n++
	}
	if len(ks) > 0 {
		for range ks[0] {
			n++
		}
	}
	return n
}

// Reset gives the field a new map in the body: Go goes on with the old map.
//
//lean:ensures true
func Reset(e *Entry) int {
	n := 0
	for k := range e.Data {
		n += len(k)
		e.Data = nil
	}
	return n
}
