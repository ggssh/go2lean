// Package strconvquote exercises quoting and escape parsing on raw bytes.
package strconvquote

import "strconv"

//lean:ensures true
func Appended(s string, r rune) string {
	b := []byte("prefix:")
	b = strconv.AppendQuoteToASCII(b, "\xff"+s)
	b = strconv.AppendQuoteToGraphic(b, "\u00a0"+s)
	b = strconv.AppendQuoteRuneToASCII(b, r)
	b = strconv.AppendQuoteRuneToGraphic(b, r)
	return string(b) + strconv.QuoteRuneToGraphic(r)
}

//lean:ensures true
func Literal(s string) (string, bool, string, bool, bool) {
	x, err := strconv.Unquote(s)
	p, e := strconv.QuotedPrefix(s)
	return x, err == nil, p, e == nil, strconv.CanBackquote(s)
}

//lean:ensures true
func Character(s string, q byte) (rune, bool, string, bool) {
	r, mb, t, err := strconv.UnquoteChar(s, q)
	return r, mb, t, err == nil
}

//lean:ensures true
func Escapes(s string) (string, string, string, bool, bool, bool) {
	x, _ := strconv.Unquote("\"\\377\\x80\\u1234\\U0001F30D\xff\"")
	y, _ := strconv.Unquote("`a\rb\xff`")
	p, _ := strconv.QuotedPrefix("\"a\\\"b\"" + s)
	_, e := strconv.Unquote("'\\ud800'")
	_, f := strconv.Unquote("'\\400'")
	_, g := strconv.Unquote("'\\x0z'")
	return x, y, p, e != nil, f != nil, g != nil
}
