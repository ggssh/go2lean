package bigint

import (
	"fmt"
	"math/big"
)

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

// Oomm is the loop of go-humanize: n is written through the pointer, the
// remainder m is a separate variable, and the receiver is also an operand.
func Oomm(n, b *big.Int, maxmag int) (float64, int) {
	mag := 0
	m := &big.Int{}
	//lean:decreases maxmag - mag + 1
	for n.Cmp(b) >= 0 {
		n.DivMod(n, b, m)
		mag++
		if mag == maxmag && maxmag >= 0 {
			break
		}
	}
	return float64(n.Int64()) + (float64(m.Int64()) / float64(b.Int64())), mag
}

func Humanate(s, base *big.Int, max int) (float64, int) {
	if s.Cmp(big.NewInt(10)) < 0 {
		return float64(s.Int64()), 0
	}
	c := (&big.Int{}).Set(s)
	return Oomm(c, base, max)
}

func AddSub(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	x.Add(x, y)
	x.Sub(x, x)
	x.Add(y, y)
	z := new(big.Int).Sub(y, x)
	z.Add(z, z)
	return lo(x)*3 + lo(y)*5 + lo(z)*7
}

func SetInt64Calls(a int64) int64 {
	x := big.NewInt(1)
	x.SetInt64(a)
	z := new(big.Int).SetInt64(a).Add(x, x)
	return lo(x)*3 + lo(z)*7
}

func Text(a, b int64) string {
	x := big.NewInt(a)
	x.Add(x, big.NewInt(b))
	var n *big.Int
	return x.String() + n.String()
}

func FormatD(a int64) (string, string, string) {
	x := big.NewInt(a)
	var n *big.Int
	return fmt.Sprintf("%d", x), fmt.Sprintf("%d B", n), fmt.Sprintf("<%d>.", new(big.Int).Add(x, x))
}
