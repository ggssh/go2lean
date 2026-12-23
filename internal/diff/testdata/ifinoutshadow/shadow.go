package errors

import stderrors "errors"

type target struct{ n int }

func (e target) Error() string { return "target" }

type parser struct{ marker int }

func (p parser) As(_ error, dst *target) bool {
	dst.n++
	return true
}

func makeTarget(n int) error { return target{n: n} }

func LocalAs() int {
	p := parser{}
	x := target{n: 4}
	if p.As(makeTarget(5), &x) {
		return x.n
	}
	return 0
}

func StandardAs() int {
	x := target{n: 4}
	if stderrors.As(makeTarget(7), &x) {
		return x.n
	}
	return 0
}
