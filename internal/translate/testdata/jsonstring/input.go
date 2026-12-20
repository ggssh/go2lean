package p

import "encoding/json"

// Quote gives the JSON text of s.
func Quote(s string) string {
	b, err := json.Marshal(s)
	if err != nil {
		return ""
	}
	return string(b)
}

// Unquote decodes a JSON string, or gives def.
func Unquote(data []byte, def string) (string, bool) {
	s := def
	err := json.Unmarshal(data, &s)
	return s, err == nil
}

// Twice decodes two documents into one variable.
func Twice(a, b string) string {
	var s string
	if err := json.Unmarshal([]byte(a), &s); err != nil {
		return ""
	}
	json.Unmarshal([]byte(b), &s)
	return s
}
