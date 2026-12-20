package zerovals

// The Go zero values of the types with fixed arrays (issue #388). Each
// function returns a number that depends on the zero value being the real
// Go zero value: a fixed array [2]byte has length 2, not 0.

type Pair [2]byte

type Rec struct {
	A [2]byte
	N int
}

type Wrap struct {
	R Rec
	P Pair
	G [2][3]byte
}

type Pairs []Pair

func lenSum(b [][2]byte) int {
	n := 0
	for i := range b {
		n += len(b[i][:]) + len(b[i])
	}
	return n
}

func MakeArrays() int { return lenSum(make([][2]byte, 3)) }

func MakeCap() int { return lenSum(make([][2]byte, 2, 5)) }

func MakeNamed() int {
	b := make([]Pair, 2)
	return len(b[1][:]) + len(b[0])
}

func MakeNamedSlice() int {
	b := make(Pairs, 2)
	return len(b[1][:]) + len(b[0])
}

func MakeStructs() int {
	b := make([]Rec, 2)
	return len(b[1].A) + len(b[0].A[:])
}

func MakeNested() int {
	b := make([][2][3]byte, 2)
	return len(b[1]) + len(b[1][1]) + len(b[0][0][:])
}

func MakeWrap() int {
	b := make([]Wrap, 2)
	return len(b[1].R.A) + len(b[0].P) + len(b[0].G[1])
}

func MakeWrite() int {
	b := make([][2]byte, 2)
	b[1][1] = 7
	return int(b[1][1]) + len(b[0])
}

func MakeInt(n int) int {
	if n < 0 || n > 4 {
		return 0
	}
	b := make([][2]byte, n)
	return lenSum(b)
}

func New() int {
	p := new([2]byte)
	q := new(Rec)
	return len(*p) + len(q.A)
}

func Var() int {
	var a [2]byte
	var r Rec
	var w Wrap
	var p Pair
	return len(a) + len(r.A) + len(w.G[2-1]) + len(p)
}

func Literal() int {
	r := Rec{N: 1}
	w := Wrap{}
	a := [3][2]byte{}
	b := [3][2]byte{{1, 2}}
	c := []Rec{{N: 1}, {}}
	return len(r.A) + len(w.R.A) + len(a[2]) + len(b[2]) + len(c[1].A) + len(c[0].A)
}

func Fields() int {
	var r Rec
	r.N = 3
	s := r
	return len(s.A[:]) + len(r.A)
}

func MapMissing() int {
	m := map[int][2]byte{}
	return len(m[1])
}

func MapMissingOk() int {
	m := map[int][2]byte{1: {1, 2}}
	v, ok := m[5]
	if ok {
		return -1
	}
	return len(v)
}

func MapStruct() int {
	m := map[string]Rec{}
	return len(m["x"].A) + len(m["y"].A)
}

func MapPair() int {
	m := map[int]Pair{}
	v := m[3]
	return len(v)
}

func MapNested() int {
	m := map[int][2][3]byte{}
	return len(m[3]) + len(m[3][1])
}

func Grow() int {
	var b [][2]byte
	//lean:decreases 3 - i
	for i := 0; i < 3; i++ {
		b = append(b, [2]byte{})
	}
	b = append(b, [2]byte{1, 2})
	return lenSum(b)
}

func GenericRec() int {
	r := Zero[Rec]()
	b := MakeGeneric[Rec](2)
	var x Box[Rec]
	return len(r.A) + len(b[1].A) + len(x.V.A) + len(First[Rec]([]Rec{}).A)
}

func Zero[T any]() T {
	var z T
	return z
}

func First[T any](s []T) T {
	var z T
	if len(s) == 0 {
		return z
	}
	return s[0]
}

type Box[T any] struct {
	V T
}

func MakeGeneric[T any](n int) []T {
	return make([]T, n)
}

func Named() (r [2]byte) {
	return
}

func NamedResult() int {
	return len(Named())
}

func PtrSlice() int {
	b := make([]*Rec, 2)
	if b[0] == nil {
		return 1
	}
	return 0
}

func Delete() int {
	m := map[int][2]byte{1: {1, 2}}
	delete(m, 1)
	return len(m[1])
}

func ArrOfArr() int {
	var a [2][3]byte
	b := make([][3]byte, 2)
	return len(a[1]) + len(b[1]) + len(a[0][:])
}

func Pointer() int {
	var p *Rec
	if p == nil {
		q := new(Rec)
		return len(q.A)
	}
	return 0
}

func Zeroed() int {
	var x [2]Rec
	return len(x[1].A)
}

func SliceOfSlices() int {
	b := make([][]byte, 2)
	return len(b[1])
}
