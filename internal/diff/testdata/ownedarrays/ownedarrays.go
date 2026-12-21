package ownedarrays

import (
	"encoding/hex"
	"fmt"
)

type ID [4]byte

func (id ID) Binary() []byte {
	return id[:]
}

func encode(dst []byte, id ID) {
	hex.Encode(dst, id[:])
}

func (id ID) Text() []byte {
	var dst [8]byte
	encode(dst[:], id)
	return dst[:]
}

func (id ID) Node() []byte {
	var node [2]byte
	copy(node[:], id[2:])
	return node[:]
}

func CopyIsolation(id ID) (byte, byte, byte) {
	a, b := id.Binary(), id.Binary()
	a[0]++
	return a[0], b[0], id[0]
}

type Version byte

func (v Version) String() string {
	return fmt.Sprintf("VERSION_%d", v)
}

type Signed int8

func (Signed) String() string {
	panic("String should not be called by plain %d")
}

func Decimal(v Signed) string {
	return fmt.Sprintf("%%:%d:%%", v)
}
