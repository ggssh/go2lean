package diff

import (
	"fmt"
	"math/big"
	"strings"
	"testing"
)

// TestBigInt uses the argument values from before each receiver update.
// In particular, go-humanize's oom and oomm both call n.DivMod(n, b, m).
func TestBigInt(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	var src strings.Builder
	src.WriteString(`import Go2Lean.BigInt
open Go2Lean Std.WP
set_option experimental.vcgen true

-- humanize decreases n while n >= base for base 1000 or 1024.
example (n base : BigInt) :
    ⦃ 1 < base.value ∧ base.value ≤ n.value ⦄ Std.bigIntDivMod n base
    ⦃ fun (q, m) => 0 ≤ q.value ∧ q.value < n.value ∧
      0 ≤ m.value ∧ m.value < base.value ∧ base.value * q.value + m.value = n.value ⦄ := by
  have h : 0 ≤ base.value → (base.value.natAbs : Int) = base.value := Int.natAbs_of_nonneg
  vcgen
  all_goals omega

example (n : BigInt) :
    ⦃ True ⦄ (do
      if ← Std.bigIntIsInt64 n then
        Std.bigNewInt (← Std.bigIntInt64 n)
      else pure n : GoM BigInt)
    ⦃ fun v => v.value = n.value ⦄ := by
  vcgen
  all_goals simp_all

example (x y : BigInt) :
    ⦃ True ⦄ (do
      let sum ← Std.bigIntAdd x y
      let diff ← Std.bigIntSub sum y
      Std.bigIntFormatD diff : GoM GoString)
    ⦃ fun s => s = GoString.ofString (toString x.value) ⦄ := by
  vcgen
  all_goals simp_all [Std.bigIntDecimal]

def observe (i : Nat) (x y : BigInt) : IO Unit := do
  let .ok copy := Std.bigIntSet x | throw (IO.userError "Set")
  let .ok mag := Std.bigIntAbs x | throw (IO.userError "Abs")
  let .ok sign := Std.bigIntSign x | throw (IO.userError "Sign")
  let .ok cmp := Std.bigIntCmp x y | throw (IO.userError "Cmp")
  let .ok sum := Std.bigIntAdd x y | throw (IO.userError "Add")
  let .ok diff := Std.bigIntSub x y | throw (IO.userError "Sub")
  let .ok decimal := Std.bigIntString x | throw (IO.userError "String")
  let .ok formatted := Std.bigIntFormatD x | throw (IO.userError "Format %d")
  let .ok bytes := formatted.concat (.ofString " B") | throw (IO.userError "suffix")
  let .ok product := Std.bigIntMul x y | throw (IO.userError "Mul")
  let .ok fits := Std.bigIntIsInt64 x | throw (IO.userError "IsInt64")
  let conversion ← if fits then do
    let .ok value := Std.bigIntInt64 x | throw (IO.userError "Int64")
    let .ok back := Std.bigNewInt value | throw (IO.userError "NewInt")
    let .ok reset := Std.bigIntSetInt64 value | throw (IO.userError "SetInt64")
    pure s!"{value} {back.value} {reset.value}"
  else pure "out-of-range"
  let d := match Std.bigIntDiv x y with
    | .ok q => toString q.value
    | .error (.panic msg) => msg
    | .error _ => "exit"
  let dm := match Std.bigIntDivMod x y with
    | .ok (q, r) => s!"{q.value} {r.value}"
    | .error (.panic msg) => msg
    | .error _ => "exit"
  let text := s!"{decimal.data.toList} {formatted.data.toList} {bytes.data.toList}"
  IO.println s!"RESULT {i} {copy.value} {mag.value} {sign} {cmp} {sum.value} {diff.value} {text} {product.value} {fits} {conversion} {d} {dm}"

def main : IO Unit := do
`)
	// Compare both successful calls and the actual panic text for zero divisors.
	division := func(f func() string) (result string) {
		defer func() {
			if v := recover(); v != nil {
				result = fmt.Sprint(v)
			}
		}()
		return f()
	}
	var want []string
	bytesOf := func(s string) string {
		return strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ")
	}
	check := func(x, y *big.Int) {
		fmt.Fprintf(&src, "  observe %d ⟨%s⟩ ⟨%s⟩\n", len(want), x, y)
		// Int64 is undefined outside this interval.
		conversion := "out-of-range"
		if x.IsInt64() {
			v := x.Int64()
			reset := new(big.Int).Set(y)
			conversion = fmt.Sprintf("%d %s %s", v, big.NewInt(v), reset.SetInt64(v))
		}
		d := division(func() string {
			z := new(big.Int).Set(y)
			return z.Div(x, z).String()
		})
		dm := division(func() string {
			n, m := new(big.Int).Set(x), new(big.Int)
			n.DivMod(n, y, m)
			return fmt.Sprintf("%s %s", n, m)
		})
		product := new(big.Int).Set(x)
		product.Mul(product, y)
		// Use the receiver as the first operand for Add and the second for Sub.
		sum, diff := new(big.Int).Set(x), new(big.Int).Set(y)
		sum.Add(sum, y)
		diff.Sub(x, diff)
		want = append(want, fmt.Sprintf("%s %s %d %d %s %s %s %s %s %s %t %s %s %s",
			new(big.Int).Set(x), new(big.Int).Abs(x), x.Sign(), x.Cmp(y),
			sum, diff, bytesOf(x.String()), bytesOf(fmt.Sprintf("%d", x)), bytesOf(fmt.Sprintf("%d B", x)),
			product, x.IsInt64(), conversion, d, dm))
	}
	for _, x := range []int64{-1 << 63, -7, -6, -1, 0, 1, 6, 7, 1<<63 - 1} {
		for _, y := range []int64{-3, -1, 0, 1, 3} {
			check(big.NewInt(x), big.NewInt(y))
		}
	}
	// Just outside int64, both humanize scale tables and a multi-word divisor.
	limit := new(big.Int).Lsh(big.NewInt(1), 63)
	check(limit, big.NewInt(1))
	check(new(big.Int).Not(limit), big.NewInt(-1))
	huge := new(big.Int).Lsh(big.NewInt(1), 512)
	negative := new(big.Int).Neg(huge)
	check(huge, negative)
	check(negative, huge)
	check(big.NewInt(0), huge)
	for _, base := range []int64{1000, 1024} {
		n := new(big.Int).Exp(big.NewInt(base), big.NewInt(10), nil)
		check(n, big.NewInt(base))
		check(n, n)
		check(new(big.Int).Neg(n), big.NewInt(0))
		check(new(big.Int).Neg(new(big.Int).Lsh(n, 200)), new(big.Int).Add(n, big.NewInt(1)))
	}
	var nilInt *big.Int
	fmt.Fprintf(&src, `  let .ok s := Std.bigIntString none | throw (IO.userError "nil String")
  let .ok d := Std.bigIntFormatD none | throw (IO.userError "nil Format")
  IO.println s!"RESULT %d {s.data.toList} {d.data.toList}"
`, len(want))
	want = append(want, bytesOf(nilInt.String())+" "+bytesOf(fmt.Sprintf("%d", nilInt)))
	got, _, err := runLean(lean, src.String())
	if err != nil {
		t.Fatal(err)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("case %d: Go %s, Lean %s", i, w, got[i])
		}
	}
}
