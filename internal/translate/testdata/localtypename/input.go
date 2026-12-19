package p

type T struct{ X int }

func (a T) M() int { return a.X + 1 }

func F(T int, x T) int { return x.M() + T }

func G(x T) int {
	T := x.X
	return T + x.M()
}
