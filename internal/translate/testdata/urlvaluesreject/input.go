package p

import "net/url"

func Index(v url.Values) string {
	return v["a"][0]
}

func Range(v url.Values) int {
	n := 0
	for _, vs := range v {
		n += len(vs)
	}
	return n
}

func Lit(s string) url.Values {
	return url.Values{"a": {s}}
}

func Del(v url.Values) {
	delete(v, "a")
}

func Conv(m map[string][]string) string {
	return url.Values(m).Encode()
}

func Ptr(v *url.Values) string {
	return v.Get("a")
}

func Alias(raw string) string {
	v, _ := url.ParseQuery(raw)
	w := v
	w.Set("a", "1")
	return v.Get("a")
}

func Nil() bool {
	var v url.Values
	return v == nil
}
