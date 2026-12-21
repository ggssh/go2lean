package bigintreject

import (
	"fmt"
	"math/big"
)

func ResultCopy(a int64) int64 {
	x := big.NewInt(a)
	y := x.Mul(x, x)
	y.Mul(y, y)
	return x.Int64()
}

func ResultReturn(a int64) *big.Int {
	x := big.NewInt(a)
	return x.Mul(x, x)
}

func ValueRecv(a int64) int64 {
	var z big.Int
	z.Mul(big.NewInt(a), big.NewInt(a))
	return z.Int64()
}

func RemSame(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	x.DivMod(x, y, x)
	return x.Int64()
}

func RemOperand(a, b int64) int64 {
	x := big.NewInt(a)
	y := big.NewInt(b)
	z := new(big.Int)
	z.DivMod(x, y, y)
	return z.Int64()
}

func CopyPtr(a int64) int64 {
	x := big.NewInt(a)
	y := x
	y.Mul(y, y)
	return x.Int64()
}

func PtrEq(a int64) bool {
	x := big.NewInt(a)
	y := big.NewInt(a)
	return x == y
}

type S struct{ n *big.Int }

func Field(a int64) int64 {
	s := S{n: big.NewInt(a)}
	s.n.Mul(s.n, s.n)
	return s.n.Int64()
}

func Slice(a int64) int64 {
	xs := []*big.Int{big.NewInt(a)}
	xs[0].Mul(xs[0], xs[0])
	return xs[0].Int64()
}

func Neg(a int64) int64 {
	x := big.NewInt(a)
	x.Neg(x)
	return x.Int64()
}

func Text(a int64) string {
	return big.NewInt(a).Text(10)
}

func AddResult(a int64) int64 {
	x := big.NewInt(a)
	y := x.Add(x, x)
	return y.Int64()
}

func FormatV(a int64) string {
	return fmt.Sprintf("%v", big.NewInt(a))
}

func FormatWidth(a int64) string {
	return fmt.Sprintf("%5d", big.NewInt(a))
}

func FormatTwo(a int64) string {
	return fmt.Sprintf("%d %d", big.NewInt(a), big.NewInt(a))
}

func FormatPct(a int64) string {
	return fmt.Sprintf("%d%%", big.NewInt(a))
}

func FormatValue(a int64) string {
	var x big.Int
	return fmt.Sprintf("%d", x)
}

func Defer(a int64) int64 {
	x := big.NewInt(a)
	defer x.Mul(x, x)
	return 1
}

func Closure(a int64) int64 {
	x := big.NewInt(a)
	f := func() { x.Mul(x, x) }
	f()
	return x.Int64()
}

func FreshAlias(a int64) int64 {
	x := big.NewInt(a)
	y := new(big.Int).Set(x)
	y.Mul(y, y)
	return x.Int64() + y.Int64()
}

func Param(z *big.Int, x *big.Int) {
	z.Mul(z, x)
}

func CallParam(a int64) int64 {
	z := big.NewInt(a)
	Param(z, z)
	return z.Int64()
}

func CallParam2(a int64) int64 {
	z := big.NewInt(a)
	w := big.NewInt(a)
	Param(z, w)
	return z.Int64()
}

func Rem2(z, m *big.Int) {
	z.DivMod(z, big.NewInt(3), m)
}

func CallRem2(a int64) int64 {
	z := big.NewInt(a)
	Rem2(z, z)
	return z.Int64()
}

func AliasAdd(a int64) string {
	x := big.NewInt(a)
	y := x
	y.Add(y, big.NewInt(1))
	return x.String()
}

func AliasSetInt64(a int64) string {
	x := big.NewInt(a)
	y := x
	y.SetInt64(7)
	return x.String()
}

func SetInt64Result(a int64) int64 {
	x := big.NewInt(a)
	y := x.SetInt64(7)
	return y.Int64()
}
