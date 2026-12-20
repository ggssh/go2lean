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

def observe (i : Nat) (x y : BigInt) : IO Unit := do
  let .ok copy := Std.bigIntSet x | throw (IO.userError "Set")
  let .ok mag := Std.bigIntAbs x | throw (IO.userError "Abs")
  let .ok sign := Std.bigIntSign x | throw (IO.userError "Sign")
  let .ok cmp := Std.bigIntCmp x y | throw (IO.userError "Cmp")
  let .ok product := Std.bigIntMul x y | throw (IO.userError "Mul")
  let .ok fits := Std.bigIntIsInt64 x | throw (IO.userError "IsInt64")
  let conversion ← if fits then do
    let .ok value := Std.bigIntInt64 x | throw (IO.userError "Int64")
    let .ok back := Std.bigNewInt value | throw (IO.userError "NewInt")
    pure s!"{value} {back.value}"
  else pure "out-of-range"
  let d := match Std.bigIntDiv x y with
    | .ok q => toString q.value
    | .error (.panic msg) => msg
    | .error _ => "exit"
  let dm := match Std.bigIntDivMod x y with
    | .ok (q, r) => s!"{q.value} {r.value}"
    | .error (.panic msg) => msg
    | .error _ => "exit"
  IO.println s!"RESULT {i} {copy.value} {mag.value} {sign} {cmp} {product.value} {fits} {conversion} {d} {dm}"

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
	check := func(x, y *big.Int) {
		fmt.Fprintf(&src, "  observe %d ⟨%s⟩ ⟨%s⟩\n", len(want), x, y)
		// Int64 is undefined outside this interval.
		conversion := "out-of-range"
		if x.IsInt64() {
			v := x.Int64()
			conversion = fmt.Sprintf("%d %s", v, big.NewInt(v))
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
		want = append(want, fmt.Sprintf("%s %s %d %d %s %t %s %s %s",
			new(big.Int).Set(x), new(big.Int).Abs(x), x.Sign(), x.Cmp(y),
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
	for _, base := range []int64{1000, 1024} {
		n := new(big.Int).Exp(big.NewInt(base), big.NewInt(10), nil)
		check(n, big.NewInt(base))
		check(n, n)
		check(new(big.Int).Neg(n), big.NewInt(0))
		check(new(big.Int).Neg(new(big.Int).Lsh(n, 200)), new(big.Int).Add(n, big.NewInt(1)))
	}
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
