package pointerarraycopy

type ID [4]byte

func (id *ID) Fill(src []byte) int { return copy(id[:], src) }

type Record struct {
	ID    ID
	Valid bool
}

func (r *Record) Fill(src []byte) int {
	n := copy(r.ID[:], src)
	r.Valid = n == len(r.ID)
	return n
}

func Array(id ID, src []byte) (ID, int) {
	n := id.Fill(src)
	return id, n
}

func Field(r Record, src []byte) (Record, int) {
	n := r.Fill(src)
	return r, n
}

func NamedResult(src []byte) (id ID, n int) {
	n = id.Fill(src)
	return
}

func ExplicitDeref(src string) (ID, int) {
	id := &ID{1, 2, 3, 4}
	n := copy((*id)[:], src)
	return *id, n
}

func NilArray() int {
	var id *ID
	return copy(id[:], []byte{})
}
