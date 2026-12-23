package ifinout

func add(a []int, delta int) bool {
	a[0] += delta
	return a[0] > 0
}

func SliceBranch(n int) int {
	a := []int{n}
	if add(a, 1) {
		return a[0]
	}
	return -a[0]
}

func SliceBorrow(n int) int {
	a := []int{1, n}
	if !add(a[1:], 2) {
		return a[1] - a[0]
	}
	return a[1] + a[0]
}

type counter struct{ n int }

func (c *counter) advance(step int) bool {
	c.n += step
	return c.n > 2
}

func ElseIf(first bool) int {
	c := counter{}
	if first {
		c.n = 100
	} else if started := c.advance(3); !(c.advance(-2)) {
		if started {
			c.n += 200
		}
	} else {
		c.n = 300
	}
	return c.n
}

func NilReceiver() int {
	var c *counter
	if c.advance(1) {
		return 1
	}
	return 2
}
