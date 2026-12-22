package jsonmarshaltext

import (
	"encoding/hex"
	"encoding/json"
	"errors"
)

type Text struct {
	Value string
	Fail  bool
}

//lean:ensures true
func Encode(value string, fail bool) ([]byte, bool) {
	b, err := json.Marshal(Text{Value: value, Fail: fail})
	return b, nil != (err)
}

func (v Text) MarshalText() ([]byte, error) {
	if v.Fail {
		return []byte("discard"), errors.New("callback failed")
	}
	return []byte(v.Value), nil
}

// A top-level value has no address available to encoding/json.
func (*Text) MarshalJSON() ([]byte, error) { return []byte("false"), nil }

type ID [2]byte

func EncodeID(a, b byte) []byte {
	out, _ := json.Marshal(ID{a, b})
	return out
}

func (id ID) MarshalText() ([]byte, error) {
	out := make([]byte, 4)
	encodeHex(out, id)
	return out, nil
}

func encodeHex(out []byte, id ID) {
	hex.Encode(out, id[:])
}
