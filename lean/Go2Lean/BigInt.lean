/-
Owned math/big.Int values used by go-humanize (#614).

Domain: non-nil pointers with no observable aliases or shallow copies of
big.Int, no Bits/SetBits sharing and enough memory for the result. A
mutator returns the value to write back to its receiver. Its arguments
are snapshots taken before mutation, so z.Mul(z, y) and z.DivMod(z, y, m)
are allowed. The old destination value is otherwise irrelevant. DivMod
requires a separate remainder destination m, distinct from z, x and y.
A returned pointer is the destination, not another independently owned
copy. Pointer equality and representation details are outside the model.
[Go 1.24.11, math/big/int.go:16–36](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L16-L36)
-/
import Go2Lean.DivMod
import Go2Lean.Slices
import Go2Lean.Strings

open Std.WP

namespace Go2Lean

/-- The mathematical value of a big.Int. A zero-initialized Int holds zero. -/
structure BigInt where
  value : Int := 0
  deriving Inhabited, Repr

namespace Std

/-- Go big.NewInt. Status: exact, including MinInt64.
[Go 1.24.11, math/big/int.go:76–92](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L76-L92) -/
def bigNewInt (x : Int64) : GoM BigInt := pure ⟨x.toInt⟩

@[spec] theorem bigNewInt_spec (x : Int64) :
    ⦃ True ⦄ bigNewInt x ⦃ fun z => z.value = x.toInt ⦄ := triple_pure rfl

/-- Go z.Set(x). Status: exact for an owned destination.
[Go 1.24.11, math/big/int.go:94–101](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L94-L101) -/
def bigIntSet (x : BigInt) : GoM BigInt := pure x

@[spec] theorem bigIntSet_spec (x : BigInt) :
    ⦃ True ⦄ bigIntSet x ⦃ fun z => z = x ⦄ := triple_pure rfl

/-- Go z.SetInt64(x). Status: exact. The previous value of z is discarded.
[Go 1.24.11, math/big/int.go:58–65](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L58-L65) -/
def bigIntSetInt64 (x : Int64) : GoM BigInt := bigNewInt x

@[spec] theorem bigIntSetInt64_spec (x : Int64) :
    ⦃ True ⦄ bigIntSetInt64 x ⦃ fun z => z.value = x.toInt ⦄ := bigNewInt_spec x

/-- Go z.Add(x, y). Status: exact on operand snapshots.
[Go 1.24.11, math/big/int.go:141–159](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L141-L159) -/
def bigIntAdd (x y : BigInt) : GoM BigInt := pure ⟨x.value + y.value⟩

@[spec] theorem bigIntAdd_spec (x y : BigInt) :
    ⦃ True ⦄ bigIntAdd x y ⦃ fun z => z.value = x.value + y.value ⦄ := triple_pure rfl

/-- Go z.Sub(x, y). Status: exact on operand snapshots.
[Go 1.24.11, math/big/int.go:162–180](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L162-L180) -/
def bigIntSub (x y : BigInt) : GoM BigInt := pure ⟨x.value - y.value⟩

@[spec] theorem bigIntSub_spec (x y : BigInt) :
    ⦃ True ⦄ bigIntSub x y ⦃ fun z => z.value = x.value - y.value ⦄ := triple_pure rfl

/-- Go x.String() calls Text(10). Unlike arithmetic, both Text and Format
accept a nil pointer. Status: exact for decimal strings that fit in Go.
[Go 1.24.11, math/big/intconv.go:21–41](https://github.com/golang/go/blob/go1.24.11/src/math/big/intconv.go#L21-L41) -/
def bigIntDecimal : Option BigInt → GoString
  | none => .ofString "<nil>"
  | some x => .ofString (toString x.value)

def bigIntString (x : Option BigInt) : GoM GoString := pure (bigIntDecimal x)

@[spec] theorem bigIntString_spec (x : Option BigInt) :
    ⦃ True ⦄ bigIntString x ⦃ fun s => s = bigIntDecimal x ⦄ := triple_pure rfl

/-- Go fmt.Sprintf("%d", x). Status: exact for the same domain as String.
Only plain %d, without width, precision or flags. Keep literal text such as
the " B" in humanateBigBytes outside this conversion.
[Go 1.24.11, math/big/intconv.go:66–165](https://github.com/golang/go/blob/go1.24.11/src/math/big/intconv.go#L66-L165) -/
def bigIntFormatD (x : Option BigInt) : GoM GoString := bigIntString x

@[spec] theorem bigIntFormatD_spec (x : Option BigInt) :
    ⦃ True ⦄ bigIntFormatD x ⦃ fun s => s = bigIntDecimal x ⦄ := bigIntString_spec x

/-- Go z.Abs(x). Status: exact for an owned destination.
[Go 1.24.11, math/big/int.go:126–131](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L126-L131) -/
def bigIntAbs (x : BigInt) : GoM BigInt := pure ⟨x.value.natAbs⟩

@[spec] theorem bigIntAbs_spec (x : BigInt) :
    ⦃ True ⦄ bigIntAbs x ⦃ fun z => z.value = (x.value.natAbs : Int) ∧ 0 ≤ z.value ⦄ :=
  triple_pure ⟨rfl, Int.natCast_nonneg _⟩

/-- Go z.Mul(x, y). Status: exact for an owned destination.
[Go 1.24.11, math/big/int.go:182–196](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L182-L196) -/
def bigIntMul (x y : BigInt) : GoM BigInt := pure ⟨x.value * y.value⟩

@[spec] theorem bigIntMul_spec (x y : BigInt) :
    ⦃ True ⦄ bigIntMul x y ⦃ fun z => z.value = x.value * y.value ⦄ := triple_pure rfl

/-- Go x.Sign. Status: exact.
[Go 1.24.11, math/big/int.go:40–55](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L40-L55) -/
def bigIntSign (x : BigInt) : GoM GoInt :=
  pure (if x.value < 0 then -1 else if x.value = 0 then 0 else 1)

@[spec] theorem bigIntSign_spec (x : BigInt) :
    ⦃ True ⦄ bigIntSign x
    ⦃ fun r => r.toInt = if x.value < 0 then -1 else if x.value = 0 then 0 else 1 ⦄ := by
  apply triple_pure
  split <;> first | rfl | split <;> rfl

/-- Go x.Cmp(y). Status: exact.
[Go 1.24.11, math/big/int.go:367–390](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L367-L390) -/
def bigIntCmp (x y : BigInt) : GoM GoInt :=
  pure (if x.value < y.value then -1 else if x.value = y.value then 0 else 1)

@[spec] theorem bigIntCmp_spec (x y : BigInt) :
    ⦃ True ⦄ bigIntCmp x y ⦃ fun r =>
      r.toInt = (if x.value < y.value then -1 else if x.value = y.value then 0 else 1) ∧
      (0 ≤ r.toInt ↔ y.value ≤ x.value) ⦄ := by
  apply triple_pure
  split
  · exact ⟨rfl, by change (0 : Int) ≤ -1 ↔ _; omega⟩
  split
  · exact ⟨rfl, by change (0 : Int) ≤ 0 ↔ _; omega⟩
  · exact ⟨rfl, by change (0 : Int) ≤ 1 ↔ _; omega⟩

/-- Go z.Div(x, y). Status: exact Euclidean quotient, also for negative
inputs. Division by zero panics.
[Go 1.24.11, math/big/int.go:298–313](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L298-L313)
[Go 1.24.11, math/big/natdiv.go:518–521](https://github.com/golang/go/blob/go1.24.11/src/math/big/natdiv.go#L518-L521) -/
def bigIntDiv (x y : BigInt) : GoM BigInt :=
  if y.value = 0 then throw (.panic "division by zero") else pure ⟨x.value / y.value⟩

theorem bigIntDiv_zero (x : BigInt) :
    bigIntDiv x default = .error (.panic "division by zero") := rfl

@[spec] theorem bigIntDiv_spec (x y : BigInt) :
    ⦃ y.value ≠ 0 ⦄ bigIntDiv x y ⦃ fun z => z.value = x.value / y.value ⦄ := by
  exact triple_of fun hy => ⟨_, ite_eq_right hy, rfl⟩

/-- Go z.DivMod(x, y, m). Status: exact for separate destinations as
specified above. The results update z and m respectively. Lean Int uses
Euclidean division: even for a negative divisor the modulus is nonnegative.
[Go 1.24.11, math/big/int.go:335–365](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L335-L365) -/
def bigIntDivMod (x y : BigInt) : GoM (BigInt × BigInt) :=
  if y.value = 0 then throw (.panic "division by zero")
  else pure (⟨x.value / y.value⟩, ⟨x.value % y.value⟩)

theorem bigIntDivMod_zero (x : BigInt) :
    bigIntDivMod x default = .error (.panic "division by zero") := rfl

/-- In go-humanize's oom and oomm, a successful loop guard and a base
greater than one give a strictly smaller nonnegative next dividend. -/
@[spec] theorem bigIntDivMod_spec (x y : BigInt) :
    ⦃ y.value ≠ 0 ⦄ bigIntDivMod x y ⦃ fun (q, m) =>
      q.value = x.value / y.value ∧ m.value = x.value % y.value ∧
      y.value * q.value + m.value = x.value ∧
      0 ≤ m.value ∧ m.value < (y.value.natAbs : Int) ∧
      (1 < y.value → y.value ≤ x.value → 0 ≤ q.value ∧ q.value < x.value) ⦄ := by
  refine triple_of fun hy => ⟨_, ite_eq_right hy, rfl, rfl, Int.mul_ediv_add_emod _ _,
    Int.emod_nonneg _ hy, Int.emod_lt _ hy, ?_⟩
  intro hb hx
  exact ⟨Int.ediv_nonneg (by omega) (by omega), ediv_lt_self' (by omega) hb⟩

/-- Go x.IsInt64. Status: exact.
[Go 1.24.11, math/big/int.go:436–443](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L436-L443) -/
def bigIntIsInt64 (x : BigInt) : GoM Bool :=
  pure (decide (-2 ^ 63 ≤ x.value ∧ x.value < 2 ^ 63))

@[spec] theorem bigIntIsInt64_spec (x : BigInt) :
    ⦃ True ⦄ bigIntIsInt64 x
    ⦃ fun r => r = true ↔ -2 ^ 63 ≤ x.value ∧ x.value < 2 ^ 63 ⦄ :=
  triple_pure decide_eq_true_iff

/-- Go x.Int64. Status: exact in signed range. Outside the range Go's
API leaves the result undefined. The executable follows Go 1.24.11's
low bits but a proof must establish the range first.
[Go 1.24.11, math/big/int.go:408–428](https://github.com/golang/go/blob/go1.24.11/src/math/big/int.go#L408-L428) -/
def bigIntInt64 (x : BigInt) : GoM Int64 := pure (Int64.ofInt x.value)

@[spec] theorem bigIntInt64_spec (x : BigInt) :
    ⦃ -2 ^ 63 ≤ x.value ∧ x.value < 2 ^ 63 ⦄ bigIntInt64 x
    ⦃ fun r => r.toInt = x.value ⦄ :=
  triple_of fun h => ⟨_, rfl, Int64.toInt_ofInt_of_le h.1 h.2⟩

end Std
end Go2Lean
