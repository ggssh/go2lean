package mapzeroopaque

import "net/http"

// The value type of the map has no zero value in the model (an interface of
// another package): m[k] of a missing key is a zero value, so the function is
// rejected with a reason. It used to crash the translator (issue #764).
func Lookup(m map[string]http.Handler, k string) bool {
	h := m[k]
	return h == nil
}

func Lookup2(m map[string]http.Handler, k string) bool {
	h, ok := m[k]
	return ok && h != nil
}
