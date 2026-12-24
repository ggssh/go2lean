// Package randomsmall has random programs with nil slices, nested defer statements and sets (issue #928).
package randomsmall

func must(x int) {
	if x%7 == 3 {
		panic("m")
	}
}

func ok(k int, m map[int]struct{}) bool {
	_, f := m[k]
	return f
}

func C1000(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	y = []int{}
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1001(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	delete(m, a)
	x = make([]int, 2)
	y = []int{1, len(x)}
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}

func C1002(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if len(x) > 0 {
		if y == nil {
			c = c*3 + 1
		}
		defer must(len(y))
		x = make([]int, 2)
		x = []int(nil)
	}
	m[a] = struct{}{}
	if ok(a%3, m) {
		if ok(a, m) {
			x = C1001(a, b, s)
			defer must(c + 1)
			if y == nil {
				return y
			} else {
				if len(y) < 0 {
					c = c*3 + 1
				}
				m[a] = struct{}{}
			}
		} else {
			y = []int{1, a % 2}
			defer must(-1)
			defer must(-1)
			y = []int{}
		}
	}
	x = []int{c + 1}
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1003(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	y = C1002(a, b, s)
	x = []int{b}
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1004(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(a % 2)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1005(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	x = []int{9}
	_, _, _, _ = c, len(x), len(y), len(m)
	return nil
}

func C1006(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(b)
	y = []int{1, c + 1}
	if y != nil {
		c = c*3 + 1
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1007(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	m[a%3] = struct{}{}
	y = append(y, len(m))
	x = append(x, s...)
	defer must(a)
	_, _, _, _ = c, len(x), len(y), len(m)
	return nil
}

func C1008(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	y = C1003(a, b, s)
	if ok(a, m) {
		if ok(a%3, m) {
			defer must(b)
			if y != nil {
				c = c*3 + 1
			}
			defer must(a % 4)
			if len(x) > a%3 {
				if x == nil {
					c = c*3 + 1
				}
				y = C1000(a, b, s)
				m[a] = struct{}{}
			}
		} else {
			if ok(len(m), m) {
				c = c*3 + 1
			}
			if c == len(m) {
				delete(m, a)
				y = C1000(a, b, s)
			}
		}
		if len(x) < 1 {
			c = c*3 + 1
		}
		if len(x) < 1 {
			c = c*3 + 1
		}
	} else {
		if y == nil {
			y = C1000(a, b, s)
			if a%2 > c+1 {
				y = C1000(a, b, s)
				y = C1003(a, b, s)
			}
		}
		if ok(8, m) {
			c = c*3 + 1
		}
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1010(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(a % 3)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1011(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	x = C1007(a, b, s)
	for _, e := range s {
		c += e % 5
		if ok(c+1, m) {
			c = c*3 + 1
		}
		delete(m, a%5)
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}

func C1012(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if len(y) < a {
		m[a%5] = struct{}{}
		return x
	} else {
		y = C1002(a, b, s)
		defer must(c + 1)
		defer must(a)
		if x == nil {
			if y != nil {
				c = c*3 + 1
			}
			y = []int{}
			y = C1002(a, b, s)
		}
	}
	if y != nil {
		delete(m, len(y))
		defer must(c)
	} else {
		if y == nil {
			switch 7 {
			case 1:
				x = []int(nil)
				if a%5 != len(m) {
					c = c*3 + 1
				}
				return x
			default:
				y = C1002(a, b, s)
				defer must(len(m))
				defer must(c + 1)
				defer must(a % 5)
			}
		}
		for _, e := range s {
			c += e % 5
			if len(y) < 2 {
				c = c*3 + 1
			}
		}
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}

func C1013(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if x != nil {
		c = c*3 + 1
	}
	if y != nil {
		c = c*3 + 1
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return nil
}

func C1014(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if c+1 != -2 {
		c = c*3 + 1
	}
	switch a % 2 {
	case 1:
		defer must(a)
		return c + len(m)
	default:
		defer must(a)
	}
	switch a % 5 {
	case 1:
		x = append(x, len(m))
		if y != nil {
			if ok(len(m), m) {
				y = make([]int, 0, 3)
			} else {
				y = make([]int, 0, 3)
				defer must(len(x))
			}
			delete(m, a)
			defer must(len(m))
		} else {
			m[c] = struct{}{}
			x = append(x, s...)
		}
		y = []int{}
		return c + len(m)
	default:
		x = append(x, s...)
		return c + len(m)
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1015(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if c+1 < c+1 {
		c = c*3 + 1
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1016(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(-3)
	y = append(y, s...)
	delete(m, len(x))
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1017(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	m[b] = struct{}{}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1018(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(a % 4)
	y = C1003(a, b, s)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1019(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(a % 5)
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1020(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(b)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1021(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	defer must(9)
	for _, e := range s {
		c += e % 5
		y = append(y, len(x))
		if y != nil {
			c = c*3 + 1
		}
	}
	x = []int(nil)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1022(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	y = append(y, s...)
	if y != nil {
		c = c*3 + 1
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1023(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	m[a%5] = struct{}{}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1024(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	for _, e := range s {
		c += e % 5
		m[a] = struct{}{}
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return []int{}
}

func C1025(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	m[c+1] = struct{}{}
	defer must(5)
	if 8 != a {
		x = C1013(a, b, s)
		defer must(c)
		m[a%3] = struct{}{}
		y = []int{1, a % 4}
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1026(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	x = nil
	delete(m, c)
	_, _, _, _ = c, len(x), len(y), len(m)
	return []int{}
}

func C1027(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	m[3] = struct{}{}
	x = C1013(a, b, s)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1028(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if x == nil {
		if ok(b, m) {
			if x != nil {
				delete(m, len(m))
			} else {
				m[a%3] = struct{}{}
			}
			x = []int{a}
		} else {
			if x == nil {
				defer must(b)
				x = append(x, s...)
				defer must(c + 1)
				delete(m, b)
			}
			if a < len(y) {
				c = c*3 + 1
			}
			y = make([]int, 0, 3)
			if x == nil {
				c = c*3 + 1
			}
		}
	} else {
		switch b {
		case 1:
			if y != nil {
				x = append(x, s...)
			}
			defer must(a % 4)
		default:
			y = make([]int, 0, 3)
			x = nil
			return c + len(m)
		}
		x = make([]int, 2)
		m[a%3] = struct{}{}
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1029(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if len(x) < 2 {
		c = c*3 + 1
	}
	defer must(len(y))
	y = C1026(a, b, s)
	if y != nil {
		if ok(len(y), m) {
			c = c*3 + 1
		}
		if ok(c+1, m) {
			c = c*3 + 1
		}
		return c + len(m)
	} else {
		x = []int{len(x)}
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1030(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	x = append(x, a, 2)
	m[0] = struct{}{}
	m[a] = struct{}{}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1031(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	m[len(y)] = struct{}{}
	if len(y) < 0 {
		if ok(b, m) {
			x = nil
			x = nil
			defer must(1)
			if y == nil {
				c = c*3 + 1
			}
		} else {
			defer must(5)
		}
		if y == nil {
			if x != nil {
				x = append(x, s...)
				defer must(0)
				if b != c {
					c = c*3 + 1
				}
			} else {
				c++
			}
		} else {
			if y != nil {
				if c == c {
					c = c*3 + 1
				}
				m[b] = struct{}{}
				y = make([]int, 0, 3)
			}
			if ok(a, m) {
				delete(m, len(y))
			}
			m[c+1] = struct{}{}
			return c + len(m)
		}
		m[9] = struct{}{}
	} else {
		x = append(x, c, 2)
		return c + len(m)
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1032(a, b int, s []int) int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if y == nil {
		x = make([]int, 2)
		return c + len(m)
	} else {
		x = append(x, a)
		defer must(b)
	}
	if x != nil {
		c = c*3 + 1
	}
	x = nil
	y = C1026(a, b, s)
	_, _, _, _ = c, len(x), len(y), len(m)
	return c + len(m)
}

func C1033(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	y = C1026(a, b, s)
	x = make([]int, 2)
	y = make([]int, 0, 3)
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1034(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	switch a {
	case 1:
		if ok(c+1, m) {
			y = C1022(a, b, s)
			defer must(a % 4)
			m[c+1] = struct{}{}
			defer must(len(m))
		} else {
			delete(m, len(m))
		}
		defer must(len(m))
	default:
		if a < len(m) {
			if len(m) == b {
				c = c*3 + 1
			}
			defer must(len(x))
			switch 6 {
			case 1:
				m[c+1] = struct{}{}
				return nil
			default:
				if len(y) == c {
					c = c*3 + 1
				}
				defer must(len(y))
			}
		}
		if len(y) > 1 {
			c = c*3 + 1
		}
		if -1 < len(x) {
			switch c + 1 {
			case 1:
				x = []int{c}
			default:
				x = append(x, s...)
				x = append(x, s...)
			}
			x = make([]int, 2)
			if x != nil {
				y = C1024(a, b, s)
				return x
			} else {
				m[len(y)] = struct{}{}
				if x == nil {
					c = c*3 + 1
				}
				return x
			}
			if c < c+1 {
				c = c*3 + 1
			}
		} else {
			if c == b {
				m[a] = struct{}{}
				x = make([]int, 2)
			}
			switch len(m) {
			case 1:
				y = C1024(a, b, s)
			default:
				y = C1025(a, b, s)
				y = append(y, a)
			}
			defer must(c + 1)
		}
	}
	if x != nil {
		c = c*3 + 1
	}
	switch a % 4 {
	case 1:
		x = append(x, s...)
		if y == nil {
			y = make([]int, 0, 3)
			return nil
		} else {
			if x == nil {
				y = []int{}
				y = C1019(a, b, s)
			} else {
				x = make([]int, 2)
			}
			m[a%4] = struct{}{}
			if c+1 != 5 {
				m[len(x)] = struct{}{}
				return x
			} else {
				if ok(c+1, m) {
					c = c*3 + 1
				}
				y = append(y, s...)
				defer must(len(x))
				y = make([]int, 0, 3)
			}
		}
		x = append(x, a, 2)
		return x
	default:
		x = append(x, len(y))
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}

func C1035(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if y == nil {
		x = append(x, c+1, 2)
		if x != nil {
			c = c*3 + 1
		}
		delete(m, b)
		return y
	} else {
		x = make([]int, 2)
		x = nil
		if ok(a, m) {
			if x == nil {
				x = append(x, s...)
				return y
			} else {
				defer must(c)
				if a > a%5 {
					c = c*3 + 1
				}
			}
			if y == nil {
				c = c*3 + 1
			}
		} else {
			x = append(x, c, 2)
			if b > len(y) {
				c++
			} else {
				y = C1024(a, b, s)
			}
			return y
		}
		defer must(c)
	}
	if x != nil {
		c = c*3 + 1
	}
	delete(m, a%4)
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1036(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	x = nil
	x = nil
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}

func C1037(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	y = append(y, s...)
	if y == nil {
		m[c+1] = struct{}{}
	} else {
		defer must(c + 1)
		if c+1 != c+1 {
			c = c*3 + 1
		}
		y = make([]int, 0, 3)
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1038(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	x = append(x, len(m), 2)
	_, _, _, _ = c, len(x), len(y), len(m)
	return y
}

func C1039(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if 3 != c+1 {
		defer must(len(x))
		switch c {
		case 1:
			defer must(c)
		default:
			x = []int(nil)
			defer must(len(y))
			return nil
		}
		defer must(a)
		return x
	}
	if len(y) < 2 {
		c = c*3 + 1
	}
	y = C1033(a, b, s)
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}

func C1040(a, b int, s []int) []int {
	c := 0
	var x []int
	y := []int{}
	m := map[int]struct{}{}
	if y != nil {
		c = c*3 + 1
	}
	m[b] = struct{}{}
	if c+1 == c {
		c = c*3 + 1
	}
	for _, e := range s {
		c += e % 5
		m[a%3] = struct{}{}
		switch c + 1 {
		case 1:
			if len(x) < 2 {
				c = c*3 + 1
			}
			return x
		default:
			delete(m, a%4)
			x = nil
			y = C1038(a, b, s)
			if c == a {
				x = C1036(a, b, s)
				delete(m, b)
			} else {
				x = C1036(a, b, s)
			}
		}
		delete(m, a)
	}
	_, _, _, _ = c, len(x), len(y), len(m)
	return x
}
