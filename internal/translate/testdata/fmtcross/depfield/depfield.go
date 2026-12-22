// Package depfield gives values of types that are local to a function and
// that have no String method: fmt calls the one of a field (issue #816).
package depfield

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type (
	IOne   interface{ One() int }
	IDeep  interface{ Deep() int }
	IPtr   interface{ Ptr() int }
	ISlice interface{ Slice() int }
	IMap   interface{ Map() int }
	IArr   interface{ Arr() int }
	IAddr  interface{ Addr() int }
	IPtrS  interface{ PtrS() int }
	IHid   interface{ Hid() int }
	IPure  interface{ Pure() int }
)

type (
	BOne   struct{}
	BDeep  struct{}
	BPtr   struct{}
	BSlice struct{}
	BMap   struct{}
	BArr   struct{}
	BAddr  struct{}
	BPtrS  struct{}
	BHid   struct{}
	BPure  struct{}
)

func (BOne) One() int     { return 1 }
func (BDeep) Deep() int   { return 1 }
func (*BPtr) Ptr() int    { return 1 }
func (BSlice) Slice() int { return 1 }
func (BMap) Map() int     { return 1 }
func (BArr) Arr() int     { return 1 }
func (*BAddr) Addr() int  { return 1 }
func (BPtrS) PtrS() int   { return 1 }
func (BHid) Hid() int     { return 1 }
func (BPure) Pure() int   { return 1 }

type P struct{}

func (P) String() string { return "p" }

//lean:trusted
func One() IOne {
	type LOne struct {
		BOne
		V A
	}
	return LOne{}
}

// Deep has the field two structs deep.
//
//lean:trusted
func Deep() IDeep {
	type M2 struct{ V A }
	type M1 struct{ W M2 }
	type LDeep struct {
		BDeep
		X M1
	}
	return LDeep{}
}

// Ptr gets its method from an embedded pointer.
//
//lean:trusted
func Ptr() IPtr {
	type LPtr struct {
		*BPtr
		V A
	}
	return LPtr{}
}

//lean:trusted
func Slice() ISlice {
	type M struct{ V A }
	type LSlice struct {
		BSlice
		L []M
	}
	return LSlice{L: []M{{}}}
}

//lean:trusted
func Map() IMap {
	type M struct{ V A }
	type LMap struct {
		BMap
		L map[string]M
	}
	return LMap{L: map[string]M{"a": {}}}
}

//lean:trusted
func Arr() IArr {
	type M struct{ V A }
	type LArr struct {
		BArr
		L [1]M
	}
	return LArr{}
}

// Addr gives a pointer: only the pointer has the method Addr.
//
//lean:trusted
func Addr() IAddr {
	type LAddr struct {
		BAddr
		V A
	}
	return &LAddr{}
}

// AP has String on the pointer only.
type AP struct{}

func (*AP) String() string { N++; return "ap" }

// PtrS gives a pointer to a type whose pointer has the String of AP.
//
//lean:trusted
func PtrS() IPtrS {
	type LPtrS struct {
		BPtrS
		AP
	}
	return &LPtrS{}
}

// Pair gives the value of One as the second of two results.
//
//lean:trusted
func Pair() (int, IOne) { return 1, One() }

// Hid has the field unexported: fmt does not call its methods.
//
//lean:trusted
func Hid() IHid {
	type LHid struct {
		BHid
		v A
	}
	return LHid{}
}

// Pure has a field with a pure String.
//
//lean:trusted
func Pure() IPure {
	type LPure struct {
		BPure
		V P
	}
	return LPure{}
}

func Count() int { return N }
