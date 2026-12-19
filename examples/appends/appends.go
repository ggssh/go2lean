// Package appends appends the elements of a slice to a slice, for go2lean
// issue #94: a = append(a, b...), x.f = append(x.f, b...), the bytes of a
// string, and an append function that returns append(p, b...). The append
// functions of issue #121 append to their parameter before they return it,
// as the helpers of go-toml do.
//
// The lengths are bounded, so that the differential test does not ask for
// a slice that is too large for memory.
package appends

// Concat gives the elements of a and then the elements of b.
//
//lean:requires len(a) < 1000 && len(b) < 1000
//lean:ensures len(result) == len(a) + len(b)
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> result[i] == a[i]
//lean:ensures forall i int :: 0 <= i && i < len(b) ==> result[len(a) + i] == b[i]
func Concat(a, b []int) []int {
	out := []int{}
	out = append(out, a...)
	out = append(out, b...)
	return out
}

// Twice gives the elements of a two times: the append reads out before it
// writes out.
//
//lean:requires len(a) < 1000
//lean:ensures len(result) == 2 * len(a)
//lean:ensures forall i int :: 0 <= i && i < len(a) ==> result[i] == a[i] && result[len(a) + i] == a[i]
func Twice(a []int) []int {
	out := []int{}
	out = append(out, a...)
	out = append(out, out...)
	return out
}

// Buf is a buffer of bytes.
type Buf struct {
	data []byte
}

// Write appends the bytes of p to the buffer.
//
//lean:requires b != nil && len(b.data) < 1000 && len(p) < 1000
//lean:ensures b != nil && len(b.data) == len(old(b).data) + len(p)
//lean:ensures forall i int :: 0 <= i && i < len(old(b).data) ==> b.data[i] == old(b).data[i]
//lean:ensures forall i int :: 0 <= i && i < len(p) ==> b.data[len(old(b).data) + i] == p[i]
func (b *Buf) Write(p []byte) {
	b.data = append(b.data, p...)
}

// WriteString appends the bytes of s to the buffer.
//
//lean:requires b != nil && len(b.data) < 1000 && len(s) < 1000
//lean:ensures b != nil && len(b.data) == len(old(b).data) + len(s)
//lean:ensures forall i int :: 0 <= i && i < len(s) ==> b.data[len(old(b).data) + i] == s[i]
func (b *Buf) WriteString(s string) {
	b.data = append(b.data, s...)
}

// Joined writes p and then s into a new buffer, and gives its bytes.
//
//lean:requires len(p) < 1000 && len(s) < 1000
//lean:ensures len(result) == len(p) + len(s)
func Joined(p []byte, s string) []byte {
	var b Buf
	b.Write(p)
	b.WriteString(s)
	return b.data
}

// AppendAll is an append function: it gives p and then xs.
//
//lean:requires len(p) < 1000 && len(xs) < 1000
//lean:ensures len(result) == len(p) + len(xs)
//lean:ensures forall i int :: 0 <= i && i < len(p) ==> result[i] == p[i]
//lean:ensures forall i int :: 0 <= i && i < len(xs) ==> result[len(p) + i] == xs[i]
func AppendAll(p []int, xs ...int) []int {
	return append(p, xs...)
}

// Rotated gives a without its first element, and then the first element:
// the append reads a part of out.
//
//lean:requires 0 < len(a) && len(a) < 1000
//lean:ensures len(result) == len(a)
//lean:ensures forall i int :: 0 <= i && i < len(a) - 1 ==> result[i] == a[i + 1]
//lean:ensures result[len(a) - 1] == a[0]
func Rotated(a []int) []int {
	out := []int{}
	out = append(out, a...)
	out = append(out, out[:1]...)
	out = out[1:]
	return out
}

// AppendKey appends k between quotes: each write of b is b = append(b, …),
// and it returns b (issue #121).
//
//lean:requires len(b) < 1000 && len(k) < 1000
//lean:ensures len(result) == len(b) + len(k) + 2
//lean:ensures forall i int :: 0 <= i && i < len(b) ==> result[i] == b[i]
//lean:ensures result[len(b)] == 34 && result[len(b) + len(k) + 1] == 34
//lean:ensures forall i int :: 0 <= i && i < len(k) ==> result[len(b) + 1 + i] == k[i]
func AppendKey(b []byte, k string) []byte {
	b = append(b, '"')
	b = append(b, k...)
	b = append(b, '"')
	return b
}

// AppendEntry appends k = v, or k alone if v is empty: an append in a
// branch, after a call of another append function.
//
//lean:requires len(b) < 1000 && len(k) < 1000 && len(v) < 1000
//lean:ensures len(v) == 0 ==> len(result) == len(b) + len(k) + 2
//lean:ensures len(v) > 0 ==> len(result) == len(b) + len(k) + 5 + len(v)
func AppendEntry(b []byte, k, v string) []byte {
	b = AppendKey(b, k)
	if len(v) > 0 {
		b = append(b, " = "...)
		b = append(b, v...)
	}
	return b
}

// AppendKeys appends each key between quotes, with a dot between two keys:
// the appends are in a loop.
//
//lean:requires len(b) < 100 && len(ks) < 8
//lean:requires forall i int :: 0 <= i && i < len(ks) ==> len(ks[i]) < 100
//lean:ensures len(result) >= len(b) + 2*len(ks)
//lean:ensures len(ks) > 0 ==> len(result) >= len(b) + 3*len(ks) - 1
func AppendKeys(b []byte, ks []string) []byte {
	//lean:invariant len(entry(b)) + 2*i <= len(b) && len(b) <= len(entry(b)) + 103*i
	//lean:invariant i > 0 ==> len(entry(b)) + 3*i - 1 <= len(b)
	for i, k := range ks {
		if i > 0 {
			b = append(b, '.')
		}
		b = AppendKey(b, k)
	}
	return b
}

// Table writes a table header and an entry into a new buffer, with the
// result of each call in the same variable.
//
//lean:requires len(name) < 100 && len(k) < 100 && len(v) < 100
//lean:ensures len(v) == 0 ==> len(result) == len(name) + len(k) + 7
//lean:ensures len(v) > 0 ==> len(result) == len(name) + len(k) + len(v) + 10
func Table(name, k, v string) []byte {
	var b []byte
	b = append(b, '[')
	b = AppendKey(b, name)
	b = append(b, ']', '\n')
	b = AppendEntry(b, k, v)
	return b
}
