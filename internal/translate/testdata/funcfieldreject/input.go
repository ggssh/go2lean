package funcfieldreject

// Struct fields of a function type that go2lean rejects (issue #91).

type Op struct {
	Apply func(int) int
}

type Box struct {
	op Op
}

type Counter struct {
	n     int
	items []int
}

func (c *Counter) Inc(x int) int {
	c.n += x
	return c.n
}

func (c Counter) First(i int) int { return c.items[i] }

func setApply(b *Box, f func(int) int) {
	b.op.Apply = f
}

// A method value with a pointer receiver writes through the pointer.
func PtrMethod(c *Counter) int {
	o := Op{Apply: c.Inc}
	return o.Apply(1)
}

// The variable changes after the literal is made.
func Late(n int) int {
	o := Op{Apply: func(x int) int { return x + n }}
	n = 5
	return o.Apply(1)
}

// The receiver changes after the method value is made.
func LateMethod(items []int) int {
	c := Counter{items: items}
	o := Op{Apply: c.First}
	c.items[0] = 9
	return o.Apply(0)
}

// A function that holds a slice parameter, stored behind a pointer: the
// caller can write the slice and call the function later.
func StoreParam(b *Box, a []int) {
	b.op = Op{Apply: func(i int) int { return a[i] }}
}

// The same through a call that keeps the function.
func StoreViaCall(b *Box, a []int) {
	setApply(b, func(i int) int { return a[i] })
}

// A method value that holds the memory of a parameter.
func StoreMethod(b *Box, c Counter) {
	b.op.Apply = c.First
}

// A function that holds a field behind a pointer.
func StoreField(b *Box, c *Counter) {
	b.op.Apply = func(i int) int { return c.items[i] }
}

// A struct with a function that holds a slice parameter, returned: the
// caller writes the slice and then calls it.
func Make(a []int) Op {
	return Op{Apply: func(i int) int { return a[i] }}
}

func UseMake() int {
	a := []int{1, 2}
	o := Make(a)
	a[0] = 5
	return o.Apply(0)
}

// A function value in a variable of the package.
var global Op

func StoreGlobal(a []int) {
	global.Apply = func(i int) int { return a[i] }
}
