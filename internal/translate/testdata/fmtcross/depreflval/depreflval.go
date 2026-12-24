// Package depreflval uses reflect without an import of it: errors of
// encoding/json have fields of type reflect.Type and reflect.Value (issue #912).
package depreflval

import "encoding/json"

type P struct {
	S []int
	N *P
}

// Conv converts s to the type of x.
func Conv(s []int, x any) any {
	p := &P{S: s}
	p.N = p
	e0 := json.Unmarshal([]byte("1"), x)
	_, e1 := json.Marshal(p)
	return e1.(*json.UnsupportedValueError).Value.Elem().Field(0).Convert(e0.(*json.InvalidUnmarshalError).Type).Interface()
}
