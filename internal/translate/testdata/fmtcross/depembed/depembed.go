// Package depembed gives values of struct types that embed a struct with an
// unexported name: fmt calls the methods of its exported fields (issue #816).
// It does not do so for the Hid ones, which are not in the errors.
package depembed

var N int

type A struct{}

func (A) String() string { N++; return "a" }

type AP struct{}

func (*AP) String() string { N++; return "ap" }

type inner struct{ V A }

type innerPtr struct{ V *AP }

type E struct{}

func (E) Error() string { N++; return "e" }

type IPkg interface{ PkgM() int }

type BPkg struct{}

func (BPkg) PkgM() int { return 1 }

//lean:trusted
func Pkg() IPkg {
	type L struct {
		BPkg
		inner
	}
	return L{}
}

type ILocal interface{ LocalM() int }

type BLocal struct{}

func (BLocal) LocalM() int { return 1 }

//lean:trusted
func Local() ILocal {
	type m struct{ V A }
	type L struct {
		BLocal
		m
	}
	return L{}
}

type IDeep interface{ DeepM() int }

type BDeep struct{}

func (BDeep) DeepM() int { return 1 }

//lean:trusted
func Deep() IDeep {
	type m struct{ V A }
	type m2 struct{ m }
	type L struct {
		BDeep
		m2
	}
	return L{}
}

type IAny interface{ AnyM() int }

type BAny struct{}

func (BAny) AnyM() int { return 1 }

//lean:trusted
func Any() IAny {
	type innerAny struct{ V any }
	type L struct {
		BAny
		innerAny
	}
	return L{innerAny: innerAny{V: A{}}}
}

type INested interface{ NestedM() int }

type BNested struct{}

func (BNested) NestedM() int { return 1 }

//lean:trusted
func Nested() INested {
	type M struct{ inner }
	type L struct {
		BNested
		V []M
	}
	return L{V: []M{{}}}
}

type IPtr interface{ PtrM() int }

type BPtr struct{}

func (BPtr) PtrM() int { return 1 }

//lean:trusted
func Ptr() IPtr {
	type L struct {
		BPtr
		innerPtr
	}
	return &L{innerPtr: innerPtr{V: &AP{}}}
}

type IHidPtr interface{ HidPtrM() int }

type BHidPtr struct{}

func (BHidPtr) HidPtrM() int { return 1 }

//lean:trusted
func HidPtr() IHidPtr {
	type m struct{ V A }
	type L struct {
		BHidPtr
		*m
	}
	return L{m: &m{}}
}

type IHidSlice interface{ HidSliceM() int }

type BHidSlice struct{}

func (BHidSlice) HidSliceM() int { return 1 }

//lean:trusted
func HidSlice() IHidSlice {
	type m []A
	type L struct {
		BHidSlice
		m
	}
	return L{m: m{{}}}
}

type IHidMap interface{ HidMapM() int }

type BHidMap struct{}

func (BHidMap) HidMapM() int { return 1 }

//lean:trusted
func HidMap() IHidMap {
	type m map[A]A
	type L struct {
		BHidMap
		m
	}
	return L{m: m{{}: {}}}
}

type IHidField interface{ HidFieldM() int }

type BHidField struct{}

func (BHidField) HidFieldM() int { return 1 }

//lean:trusted
func HidField() IHidField {
	type m struct{ V A }
	type L struct {
		BHidField
		x m
	}
	return L{}
}

type IMapKey interface{ MapKeyM() int }

type BMapKey struct{}

func (BMapKey) MapKeyM() int { return 1 }

//lean:trusted
func MapKey() IMapKey {
	type L struct {
		BMapKey
		V map[A]int
	}
	return L{V: map[A]int{{}: 1}}
}

type IErr interface{ ErrM() int }

type BErr struct{}

func (BErr) ErrM() int { return 1 }

//lean:trusted
func Err() IErr {
	type L struct {
		BErr
		V E
	}
	return L{}
}

func Count() int { return N }
