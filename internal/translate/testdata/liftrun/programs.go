// Programs with function literals that share variables with their function, for
// TestLiftedProgramsRun: each has the type func(a, b int, s []int) (int, []int).
package p

import (
	"strconv"
	"strings"
)

func C01(a, b int, s []int) (int, []int) { // counter
	n := a
	inc := func() { n++ }
	inc()
	inc()
	return n, nil
}
func C02(a, b int, s []int) (int, []int) { // result after change
	n := a
	get := func() int { return n }
	n += b
	x := get()
	n = 7
	return x*100 + get(), nil
}
func C03(a, b int, s []int) (int, []int) { // shadow at the call
	n := a
	add := func(k int) { n += k }
	{
		n := 5
		add(n)
		_ = n
	}
	return n, nil
}
func C04(a, b int, s []int) (int, []int) { // argument reads the variable that the call writes
	n := a
	add := func(k int) { n += k }
	add(n)
	add(n)
	return n, nil
}
func C05(a, b int, s []int) (int, []int) { // append to a captured slice
	var out []int
	push := func(x int) { out = append(out, x) }
	for _, x := range s {
		if x > a {
			push(x)
		}
	}
	push(b)
	return len(out), out
}
func C06(a, b int, s []int) (int, []int) { // recursion with memo
	memo := map[int]int{}
	var fib func(int) int
	fib = func(n int) int {
		if n < 2 {
			return n
		}
		if v, ok := memo[n]; ok {
			return v
		}
		x := fib(n - 1)
		y := fib(n - 2)
		memo[n] = x + y
		return x + y
	}
	k := a % 20
	if k < 0 {
		k = -k
	}
	r := fib(k)
	return r + len(memo), nil
}
func C07(a, b int, s []int) (int, []int) { // per iteration variables
	t := 0
	for i := 0; i < 3; i++ {
		k := i * a
		add := func() { t += k + i; k++ }
		add()
		add()
		t += k
	}
	return t, nil
}
func C08(a, b int, s []int) (int, []int) { // the literal changes the loop variable
	t := 0
	for i := 0; i < 10; i++ {
		skip := func() { i += 2 }
		t += i
		skip()
	}
	return t, nil
}
func C09(a, b int, s []int) (int, []int) { // nested literals
	n, m := a, b
	f := func(x int) int {
		g := func(y int) { n += y; m-- }
		g(x)
		g(x + m)
		return n
	}
	r := f(1)
	r += f(2)
	return r + n*m, nil
}
func C10(a, b int, s []int) (int, []int) { // named results
	n := 0
	f := func(x int) (q, r int) {
		q = x / 3
		n++
		if x > 5 {
			return
		}
		r = x % 3
		return r, q
	}
	x, y := f(a)
	z, w := f(b)
	return x + 10*y + 100*z + 1000*w + n, nil
}
func C11(a, b int, s []int) (int, []int) { // mutual recursion
	n := 0
	var even, odd func(int) bool
	even = func(k int) bool {
		n++
		if k <= 0 {
			return true
		}
		return odd(k - 1)
	}
	odd = func(k int) bool {
		n += 2
		if k <= 0 {
			return false
		}
		return even(k - 1)
	}
	if even(a % 9) {
		n += 1000
	}
	return n, nil
}
func C12(a, b int, s []int) (int, []int) { // called in place
	n := a
	func() {
		n *= 2
		if n > 10 {
			return
		}
		n++
	}()
	x := func(k int) int { n--; return k * n }(b)
	return n + x, nil
}

type T struct {
	x, y int
	arr  [3]int
	in   struct{ z int }
}

func (t *T) Inc()    { t.x++ }
func (t T) Sum() int { return t.x + t.y + t.arr[1] + t.in.z }

func C13(a, b int, s []int) (int, []int) { // struct and array
	var t T
	arr := [3]int{a, b, 1}
	f := func(k int) {
		t.x += k
		t.Inc()
		t.arr[1] = k
		t.in.z -= k
		arr[2] += t.x
		arr[0], arr[1] = arr[1], arr[0]
	}
	f(a)
	f(b)
	c := t
	f(3)
	return t.Sum()*7 + c.Sum(), arr[:]
}
func C14(a, b int, s []int) (int, []int) { // struct assigned whole
	t := T{x: a}
	f := func() { t = T{y: t.x + 1} }
	f()
	f()
	return t.x*10 + t.y, nil
}
func C15(a, b int, s []int) (int, []int) { // pointer to a captured variable
	n := a
	f := func() {
		p := &n
		*p += 2
	}
	f()
	n++
	f()
	return n, nil
}
func C16(a, b int, s []int) (int, []int) { // a pointer outside that the literal does not know
	n := a
	p := &n
	f := func() int { *p = 5; return n }
	return f() + n, nil
}
func C17(a, b int, s []int) (int, []int) { // write through the slice
	x := append([]int(nil), s...)
	set := func(i, v int) {
		if i >= 0 && i < len(x) {
			x[i] = v
		}
	}
	set(0, a)
	set(1, b)
	return len(x), x
}
func C18(a, b int, s []int) (int, []int) { // panics
	n := a
	f := func(i int) { n += s[i] }
	f(0)
	f(1)
	return n, nil
}
func C19(a, b int, s []int) (int, []int) { // constants of the function
	const (
		lo = iota + 1
		mid
		hi
	)
	const name = "a\"b\n"
	const r = 'x'
	st := map[int]int{}
	mark := func(k int) {
		switch st[k] {
		case 0:
			st[k] = lo
		case lo:
			st[k] = mid
		default:
			st[k] = hi + len(name) + int(r)
		}
	}
	mark(a)
	mark(b)
	mark(a)
	mark(a)
	return st[a]*100 + st[b], nil
}
func C20(a, b int, s []int) (int, []int) { // strings.Builder
	var sb strings.Builder
	w := func(x int) { sb.WriteString(strconv.Itoa(x)); sb.WriteByte(',') }
	w(a)
	w(b)
	return len(sb.String()), nil
}
func C21(a, b int, s []int) (int, []int) { // variadic
	n := 0
	f := func(k int, xs ...int) {
		for _, x := range xs {
			n += x * k
		}
		n++
	}
	f(1)
	f(2, a, b)
	f(3, s...)
	return n, nil
}
func C22(a, b int, s []int) (int, []int) { // DFS on an adjacency list
	adj := [][]int{{1, 2}, {3}, {3}, {}, {0}}
	seen := make([]bool, len(adj))
	var order []int
	var visit func(int)
	visit = func(i int) {
		if seen[i] {
			return
		}
		seen[i] = true
		for _, j := range adj[i] {
			visit(j)
		}
		order = append(order, i)
	}
	visit(((a % 5) + 5) % 5)
	visit(((b % 5) + 5) % 5)
	return len(order), order
}
func C23(a, b int, s []int) (int, []int) { // conditional set of the function: not lifted
	n := 0
	f := func() { n++ }
	if a > 0 {
		f = func() { n += 10 }
	}
	f()
	return n, nil
}
func C24(a, b int, s []int) (int, []int) { // a write in an if and an early return
	n := a
	limit := func() bool {
		if n > 3 {
			n = 3
			return true
		}
		return false
	}
	if limit() {
		return n, nil
	}
	n += b
	if !limit() {
		n = -n
	}
	return n, nil
}
func C25(a, b int, s []int) (int, []int) { // short variable redeclaration in the literal
	n, e := a, 0
	f := func(k int) {
		n, m := k, 1
		n += m
		e += n
	}
	f(a)
	f(b)
	n, z := 9, 1
	f(z)
	return n + e, nil
}
func C26(a, b int, s []int) (int, []int) { // range with = on a captured variable
	i, v := 0, 0
	f := func() {
		for i, v = range s {
			if v == a {
				break
			}
		}
	}
	f()
	return i*10 + v, nil
}
func C27(a, b int, s []int) (int, []int) { // label and continue in the literal
	n := 0
	f := func(k int) {
	outer:
		for i := 0; i < 4; i++ {
			for j := 0; j < 4; j++ {
				if j == k {
					continue outer
				}
				if i == 3 {
					break outer
				}
				n += i*j + 1
			}
		}
	}
	f(a)
	f(2)
	return n, nil
}
func C28(a, b int, s []int) (int, []int) { // the literal calls a literal that writes a variable that it reads
	n := a
	bump := func() { n++ }
	f := func() int { x := n; bump(); y := n; bump(); return x*100 + y*10 + n }
	return f() + n, nil
}
func C29(a, b int, s []int) (int, []int) { // a declaration after a literal
	x := 1
	f := func() int { x++; return x }
	y := f()
	var z = f()
	return x + y*10 + z*100, nil
}
func C30(a, b int, s []int) (int, []int) { // map replaced
	m := map[int]int{1: 1}
	reset := func() { m = map[int]int{} }
	put := func(k int) { m[k] += 2 }
	put(1)
	old := len(m)
	reset()
	put(a)
	put(b)
	return m[1]*100 + len(m)*10 + old, nil
}
func C31(a, b int, s []int) (int, []int) { // defer in the literal
	n := a
	log := 0
	f := func(k int) int {
		defer func() { log++ }()
		n += k
		return n
	}
	x := f(1)
	x += f(2)
	return x + log*1000, nil
}
func C32(a, b int, s []int) (int, []int) { // slice aliasing with the caller
	x := []int{a, b, 3, 4}
	y := x[:2]
	f := func(v int) { y = append(y, v) }
	f(9)
	return len(y), x
}
func C33(a, b int, s []int) (int, []int) { // stale length
	x := make([]int, 0, 8)
	f := func(v int) []int { x = append(x, v); return x }
	p := f(1)
	x = x[:0]
	q := f(2)
	return p[0]*10 + q[0], nil
}
func C34(a, b int, s []int) (int, []int) { // recursion that changes a depth
	depth, most := 0, 0
	var walk func(int)
	walk = func(k int) {
		depth++
		defer func() { depth-- }()
		if depth > most {
			most = depth
		}
		if k > 0 {
			walk(k - 2)
			walk(k / 2)
		}
	}
	walk(a % 8)
	return most*10 + depth, nil
}
func C35(a, b int, s []int) (int, []int) { // backtracking
	cur, best := 0, 0
	var try func(int)
	try = func(i int) {
		if i >= len(s) || i > 6 {
			if cur > best {
				best = cur
			}
			return
		}
		cur += s[i]
		try(i + 1)
		cur -= s[i]
		try(i + 1)
	}
	try(0)
	return best*10 + cur, nil
}
func C36(a, b int, s []int) (int, []int) { // types with names of locals
	string := a
	f := func(int int) { string += int }
	f(b)
	return string, nil
}
func C37(a, b int, s []int) (int, []int) { // switch in the literal on a captured any
	var v any = a
	f := func() int {
		switch x := v.(type) {
		case int:
			v = "s"
			return x
		case string:
			v = 3
			return len(x)
		}
		return -1
	}
	return f() + f()*100 + f()*10000, nil
}
func C38(a, b int, s []int) (int, []int) { // panic in the literal after a write
	n := a
	f := func(d int) int { n++; return n / d }
	return f(b) + n, nil
}
func C39(a, b int, s []int) (int, []int) { // the call in a loop condition
	n := a % 10
	more := func() bool { n--; return n > 0 }
	c := 0
	for more() {
		c++
	}
	return c, nil
}
func C40(a, b int, s []int) (int, []int) { // swap
	x, y := a, b
	swap := func() { x, y = y, x }
	swap()
	swap()
	swap()
	return x*3 + y, nil
}
func C41(a, b int, s []int) (int, []int) { // the parameters of the function
	add := func() { a += b; s = append(s, a) }
	add()
	add()
	return a, s
}
func C42(a, b int, s []int) (r int, o []int) { // named results of the function
	f := func(k int) { r += k; o = append(o, k) }
	f(a)
	f(b)
	return r + 1, o
}
func C43(a, b int, s []int) (int, []int) { // unnamed and blank parameters
	n := 0
	f := func(int, string) { n++ }
	g := func(_ int, _ ...int) { n += 2 }
	f(a, "")
	g(a, b, b)
	return n, nil
}
func C44(a, b int, s []int) (int, []int) { // closure stored: a counter for each
	var fs []func() int
	for i := 0; i < 3; i++ {
		c := i
		fs = append(fs, func() int { c++; return c })
	}
	return fs[0]() + fs[0]() + fs[1](), nil
}
func C45(a, b int, s []int) (int, []int) { // closure passed
	n := 0
	each := func(f func(int)) {
		for _, x := range s {
			f(x)
		}
	}
	each(func(x int) { n += x })
	return n, nil
}
func C46(a, b int, s []int) (int, []int) { // defer of the literal
	n := a
	f := func() { n++ }
	func() {
		defer f()
		n *= 2
	}()
	return n, nil
}
func C47(a, b int, s []int) (int, []int) { // go to a type declared in the function
	type K struct{ v int }
	k := K{a}
	f := func(d int) { k.v += d }
	f(b)
	return k.v, nil
}
func C48(a, b int, s []int) (int, []int) { // comparison with nil
	n := 0
	var f func()
	if a > 0 {
		f = func() { n++ }
	}
	if f != nil {
		f()
	}
	return n, nil
}
func C49(a, b int, s []int) (int, []int) { // two results used at once
	n := 0
	next := func() (int, bool) { n++; return n, n < 3 }
	t := 0
	for {
		v, ok := next()
		t += v
		if !ok {
			break
		}
	}
	return t, nil
}
func C50(a, b int, s []int) (int, []int) { // the value of a call and the variable in one statement
	n := a
	f := func() int { n += 10; return 1 }
	m := map[int]int{}
	k := f()
	m[n] = k
	n = f() + 2
	return n*10 + len(m), nil
}

func C51(a, b int, s []int) (int, []int) { // a call before the second literal is set: a panic
	n := 0
	var even, odd func(int) bool
	even = func(k int) bool { n++; return k <= 0 || odd(k-1) }
	var first = even(a)
	odd = func(k int) bool { n++; return k > 0 && even(k-1) }
	if first && odd(b) {
		n += 100
	}
	return n, nil
}

func C52(a, b int, s []int) (int, []int) { // the same, with both set before the call
	n := 0
	var even, odd func(int) bool
	even = func(k int) bool { n++; return k <= 0 || odd(k-1) }
	odd = func(k int) bool { n++; return k > 0 && even(k-1) }
	var first = even(a)
	if first && odd(b) {
		n += 100
	}
	return n, nil
}

// Each program from here to C73 is for one check of the rewrite: without the
// check, the new program is another one, or does not compile.

func C53(a, b int, s []int) (int, []int) { // a literal called in place, before the second one is set: a panic
	x := b
	var f, g func(int)
	f = func(d int) {
		x += d
		if d > 0 {
			g(d - 1)
		}
	}
	y := func() int { f(a); return 1 }()
	g = func(d int) {
		x -= 3
		if d > 0 {
			f(d - 1)
		}
	}
	g(b)
	return x + y, nil
}
func C54(a, b int, s []int) (int, []int) { // an assignment that calls the first literal
	n := 0
	var even, odd func(int) bool
	even = func(k int) bool { n++; return k <= 0 || odd(k-1) }
	first := even(a)
	odd = func(k int) bool { n++; return k > 0 && even(k-1) }
	if first && odd(b) {
		n += 100
	}
	return n, nil
}
func C55(a, b int, s []int) (int, []int) { // an if that calls the first literal
	n := 0
	var even, odd func(int) bool
	even = func(k int) bool { n++; return k <= 0 || odd(k-1) }
	if even(a) {
		n += 1000
	}
	odd = func(k int) bool { n++; return k > 0 && even(k-1) }
	if odd(b) {
		n += 100
	}
	return n, nil
}
func C56(a, b int, s []int) (int, []int) { // var with a value that calls the first literal
	n := 0
	var even, odd func(int) bool
	even = func(k int) bool { n++; return k <= 0 || odd(k-1) }
	var first = even(a)
	odd = func(k int) bool { n++; return k > 0 && even(k-1) }
	if first && odd(b) {
		n += 100
	}
	return n, nil
}

type liftCounter struct{ n int }

func (c *liftCounter) add(d int) { c.n += d }

func (c liftCounter) sum(d int) int { return c.n + d }

func C57(a, b int, s []int) (int, []int) { // a method with a pointer receiver
	var c liftCounter
	n := 0
	f := func(d int) { c.add(d); n = c.sum(1) }
	f(a)
	f(b)
	return c.n*10 + n, nil
}
func C58(a, b int, s []int) (int, []int) { // the address of the variable
	x, n := a, 0
	f := func(d int) { p := &x; *p += d; n++ }
	f(b)
	f(b)
	return x*10 + n, nil
}
func C59(a, b int, s []int) (int, []int) { // a range that assigns
	i, x, n := -1, -1, 0
	f := func() {
		for i, x = range s {
			n++
		}
	}
	f()
	return i*100 + x*10 + n, nil
}
func C60(a, b int, s []int) (int, []int) { // another n hides the captured one at the call
	n := a
	f := func() { n += 5 }
	for n := 0; n < 3; n++ {
		f()
	}
	return n, nil
}
func C61(a, b int, s []int) (int, []int) { // f captures what g captures
	x, y := a, b
	g := func(d int) { y += d }
	f := func(d int) { x++; g(d); g(x) }
	f(1)
	f(2)
	return x*100 + y, nil
}
func C62(a, b int, s []int) (int, []int) { // the same, and another y hides y in f
	x, y := a, b
	g := func(d int) { y += d }
	f := func(d int) { x++; y := x; g(d + y) }
	f(1)
	f(2)
	return x*100 + y, nil
}
func C63(a, b int, s []int) (int, []int) { // local constants with a type and without one
	const c = 1 << 7
	const small int8 = 100
	const r, t, ok = 'a', "xyz", 1 < 2
	n := 0
	f := func(d int8) {
		x := small
		x += d
		n += int(x) + c + len(t) + int(r)
		if ok {
			n++
		}
	}
	f(int8(a))
	f(int8(b) + 40)
	return n, nil
}

type liftKind int8

func (k liftKind) wide() int { return int(k) * 2 }

func C64(a, b int, s []int) (int, []int) { // a local type with the name of a type of the package
	type liftKind int
	n := 0
	f := func(d int) { n += int(liftKind(d) * 100) }
	f(a)
	f(b)
	return n, nil
}
func C65(a, b int, s []int) (int, []int) { // a local constant with the name of one of the package
	const liftLimit = 9
	n := 0
	f := func(d int) { n += liftLimit * d }
	f(a)
	return n, nil
}

const liftLimit = 2

func C66(a, b int, s []int) (int, []int) { // the type of a captured variable
	k := liftKind(a)
	f := func(d int) { k += liftKind(d) }
	f(b)
	return k.wide(), nil
}
func C67(a, b int, s []int) (int, []int) { // a slice of an array
	arr := [3]int{a, b, 1}
	n := 0
	f := func(d int) { t := arr[:]; t[1] += d; n++ }
	f(4)
	return arr[0] + arr[1]*10 + n, nil
}
func C68(a, b int, s []int) (int, []int) { // a use of the first literal, in the block of an if between the two
	n := 0
	var f, g func(int) int
	f = func(d int) int { n++; return g(d) }
	{
		n += 10
	}
	g = func(d int) int { n--; return d }
	return f(a)*100 + n, nil
}
func C69(a, b int, s []int) (int, []int) { // the literals are values of one name each, and one is set two times
	n := 0
	var f func()
	f = func() { n++ }
	f()
	f = func() { n += 10 }
	f()
	return n, nil
}
func C70(a, b int, s []int) (int, []int) { // copy and delete write the variables
	arr := make([]int, 2)
	m := map[int]int{1: a, 2: b}
	f := func(k int) { delete(m, k); copy(arr, s); arr = append(arr, k) }
	f(1)
	f(3)
	return len(m)*10 + len(arr), arr
}
func C71(a, b int, s []int) (int, []int) { // the literal sees the change of the variable after it
	n, x := 0, a
	f := func() { n += x }
	x = b
	f()
	x++
	f()
	return n, nil
}
func C72(a, b int, s []int) (int, []int) { // a constant of a type of the package
	const k liftKind = 3
	n := 0
	f := func(d int) { n += k.wide() + d }
	f(a)
	return n, nil
}
func C73(a, b int, s []int) (int, []int) { // an array and a struct are not shared by a copy
	c := liftCounter{a}
	arr := [2]int{a, b}
	f := func(d int) {
		q := arr
		q[0] = 9
		arr[1] += d
		e := c
		e.n = 5
		c.n += d
	}
	f(b)
	return c.n*10 + arr[0] + arr[1], nil
}
