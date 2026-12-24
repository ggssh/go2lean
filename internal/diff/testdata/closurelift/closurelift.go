// Package closurelift has function literals that change the variables around them
// (issue #928).
package closurelift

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
	//lean:decreases n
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
	//lean:decreases 3 - i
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
	//lean:decreases 10 - i
	for i := 0; i < 10; i++ {
		skip := func() { i += 2 }
		t += i
		skip()
	}
	return t, nil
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

type Z struct{ z int }

type T struct {
	x, y int
	arr  [3]int
	in   Z
}

func (t *T) Inc()    { t.x++ }
func (t T) Sum() int { return t.x + t.y + t.arr[1] + t.in.z }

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
func C35(a, b int, s []int) (int, []int) { // backtracking
	cur, best := 0, 0
	var try func(int)
	//lean:decreases 7 - i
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
func C40(a, b int, s []int) (int, []int) { // swap
	x, y := a, b
	swap := func() { x, y = y, x }
	swap()
	swap()
	swap()
	return x*3 + y, nil
}
func C43(a, b int, s []int) (int, []int) { // unnamed and blank parameters
	n := 0
	f := func(int, string) { n++ }
	g := func(_ int, _ ...int) { n += 2 }
	f(a, "")
	g(a, b, b)
	return n, nil
}
