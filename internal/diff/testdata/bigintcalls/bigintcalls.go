package bigintcalls

import "math/big"

// lo gives the low part of a big integer that is in range, or a marker.
func lo(z *big.Int) int64 {
	if z.IsInt64() {
		return z.Int64()
	}
	return int64(z.Sign()) * 1000003
}

func MulAlias(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	x.Mul(x, y)
	x.Mul(x, x)
	x.Mul(x, x)
	return lo(x) + int64(x.Sign())
}

func MulFresh(a, b int64) int64 {
	z := new(big.Int).Mul(big.NewInt(a), big.NewInt(b))
	z2 := (&big.Int{}).Set(z)
	z2.Mul(z2, big.NewInt(a))
	return lo(z) + lo(z2)
}

func DivEuclid(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	z := new(big.Int).Div(x, y)
	return lo(z)
}

func DivAlias(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	x.Div(x, y)
	return lo(x)
}

func DivModBoth(a, b int64) (int64, int64) {
	x := big.NewInt(a)
	y := big.NewInt(b)
	m := new(big.Int)
	q := new(big.Int)
	q.DivMod(x, y, m)
	return lo(q), lo(m)
}

func DivModInPlace(a, b int64) (int64, int64) {
	n := big.NewInt(a)
	y := big.NewInt(b)
	m := new(big.Int)
	n.DivMod(n, y, m)
	return lo(n), lo(m)
}

func DivModDivisorAlias(a, b int64) (int64, int64) {
	n := big.NewInt(a)
	y := big.NewInt(b)
	m := new(big.Int)
	y.DivMod(n, y, m)
	return lo(y), lo(m)
}

func AbsSet(a int64) int64 {
	x := big.NewInt(a)
	y := new(big.Int)
	y.Abs(x)
	x.Abs(x)
	z := new(big.Int).Abs(y)
	return lo(x)*3 + lo(y)*5 + lo(z)*7
}

func SetSelf(a int64) int64 {
	x := big.NewInt(a)
	x.Set(x)
	return lo(x)
}

func CmpSign(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	return int64(x.Cmp(y))*10 + int64(x.Sign()) + int64(y.Cmp(y))
}

func Int64Wrap(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	x.Mul(x, y)
	x.Mul(x, y)
	if x.IsInt64() {
		return 1
	}
	return x.Int64()
}

func NilMul(a int64) int64 {
	var z *big.Int
	x := big.NewInt(a)
	z.Mul(x, x)
	return 1
}

func NilArgMul(a int64) int64 {
	var y *big.Int
	x := big.NewInt(a)
	x.Mul(x, y)
	return 1
}

func NilSetSelf() int64 {
	var z *big.Int
	z.Set(z)
	return 1
}

func NilSetOther(a int64) int64 {
	var z *big.Int
	x := big.NewInt(a)
	z.Set(x)
	return 1
}

func NilSetArg(a int64) int64 {
	var z *big.Int
	x := big.NewInt(a)
	x.Set(z)
	return 1
}

func NilCmpBoth() int64 {
	var x, y *big.Int
	return int64(x.Cmp(y))
}

func NilCmpOne(a int64) int64 {
	var y *big.Int
	x := big.NewInt(a)
	return int64(x.Cmp(y))
}

func NilCmpOne2(a int64) int64 {
	var y *big.Int
	x := big.NewInt(a)
	return int64(y.Cmp(x))
}

func NilSign() int64 {
	var x *big.Int
	return int64(x.Sign())
}

func NilInt64() int64 {
	var x *big.Int
	return x.Int64()
}

func NilIsInt64() bool {
	var x *big.Int
	return x.IsInt64()
}

func NilAbs(a int64) int64 {
	var x *big.Int
	y := big.NewInt(a)
	x.Abs(y)
	return 1
}

func NilAbsBoth() int64 {
	var x *big.Int
	x.Abs(x)
	return 1
}

func NilDivZero(a int64) int64 {
	var z *big.Int
	x := big.NewInt(a)
	y := big.NewInt(0)
	z.Div(x, y)
	return 1
}

func NilDivModM(a, b int64) int64 {
	var m *big.Int
	x := big.NewInt(a)
	y := big.NewInt(b)
	z := new(big.Int)
	z.DivMod(x, y, m)
	return 1
}

type S struct{ n *big.Int }

func CopyPtr(a int64) int64 {
	x := big.NewInt(a)
	y := x
	y.Mul(y, y)
	return x.Int64()
}

func Field(a int64) int64 {
	s := S{n: big.NewInt(a)}
	s.n.Mul(s.n, s.n)
	return s.n.Int64()
}

func FieldPtr(a int64) int64 {
	s := &S{n: big.NewInt(a)}
	s.n.Mul(s.n, s.n)
	return s.n.Int64()
}

func Slice(a int64) int64 {
	xs := []*big.Int{big.NewInt(a), big.NewInt(3)}
	xs[0].Mul(xs[0], xs[1])
	return xs[0].Int64()*10 + xs[1].Int64()
}

func Param(z *big.Int, x *big.Int) {
	z.Mul(z, x)
}

func CallParam(a int64) int64 {
	z := big.NewInt(a)
	w := big.NewInt(3)
	Param(z, w)
	Param(z, w)
	return z.Int64()*10 + w.Int64()
}

func Ret(a int64) int64 {
	x := mk(a)
	x.Mul(x, x)
	return x.Int64()
}

func mk(a int64) *big.Int {
	x := big.NewInt(a)
	x.Mul(x, big.NewInt(2))
	return x
}

func Branch(a int64) int64 {
	var z *big.Int
	if a > 3 {
		z = big.NewInt(a)
	} else {
		z = big.NewInt(-a)
	}
	z.Mul(z, z)
	if z.Sign() > 0 {
		return z.Int64()
	}
	return 0
}

func SelfInArgs(a int64) int64 {
	x := big.NewInt(a)
	y := new(big.Int).Mul(x, x)
	x.Mul(y, y)
	return x.Int64() + y.Int64()
}

func ChainFresh(a int64) int64 {
	x := big.NewInt(a)
	z := new(big.Int).Set(x).Mul(x, x).Abs(x)
	return z.Int64()*10 + x.Int64()
}

func SetAlias2(a int64) int64 {
	x := big.NewInt(a)
	y := x
	y.Set(big.NewInt(7))
	return x.Int64()
}

func Two2(a int64) int64 {
	x := big.NewInt(a)
	y := x
	x.Mul(x, big.NewInt(3))
	y.Mul(y, big.NewInt(5))
	return x.Int64()*100000 + y.Int64()
}
