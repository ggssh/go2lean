package p

import "net/url"

// Param gives the value of a query parameter, or "".
func Param(raw, key string) string {
	v, err := url.ParseQuery(raw)
	if err != nil {
		return ""
	}
	return v.Get(key)
}

// Build makes a query string.
func Build(a, b string) string {
	v := url.Values{}
	v.Set("a", a)
	v.Add("b", b)
	v.Add("b", a)
	v.Del("c")
	return v.Encode()
}

func Has(u *url.URL, k string) bool {
	q := u.Query()
	return q.Has(k)
}

func Fill(v url.Values, k string) {
	v.Set(k, "x")
}

func Use(k string) bool {
	v := make(url.Values)
	Fill(v, k)
	return v.Has(k)
}
