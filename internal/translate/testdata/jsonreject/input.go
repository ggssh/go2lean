package p

import "encoding/json"

type Name string

func (n *Name) UnmarshalJSON(b []byte) error { *n = "x"; return nil }

type Point struct{ X, Y int }

func Named(data []byte) Name {
	var n Name
	json.Unmarshal(data, &n)
	return n
}

func Struct(data []byte) Point {
	var p Point
	json.Unmarshal(data, &p)
	return p
}

func Marshal(p Point) []byte {
	b, _ := json.Marshal(p)
	return b
}

func MarshalAny(v any) []byte {
	b, _ := json.Marshal(v)
	return b
}

func Err(data []byte) error {
	var s string
	return json.Unmarshal(data, &s)
}

func Text(data []byte) string {
	var s string
	if err := json.Unmarshal(data, &s); err != nil {
		return err.Error()
	}
	return s
}

var global string

func Global(data []byte) {
	json.Unmarshal(data, &global)
}

func Ptr(data []byte, p *string) {
	json.Unmarshal(data, p)
}
