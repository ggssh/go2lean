/-
Models of floating-point numbers (issue #60): `float64` is the Lean `Float`
and `float32` is `Float32`, and the models of `math` and `strconv` functions
on them.

`vcgen` and `simp` do not unfold Lean's `Float` operations: a proof with them
knows no value and no order of a float (the kernel of Lean 4.36 can compute one,
`Float.Model`, so `decide` can show a value for one input). What a proof about a
function with floats shows is:

* the function does not panic (a float operation never panics: division by
  zero gives an infinity or NaN, as in Go),
* its integer and boolean results, and its other results, in the terms that
  do not need a float value, and
* each equation of this file, such as `mathAbs x = Float.abs x`.

The compiled model (`go2lean run-diff`) computes with the machine's IEEE 754
doubles, as Go does, so the differential test compares the float values bit
for bit (all NaNs are "NaN"). The functions that give text or a value that the
model does not know (`formatFloatText`, `parseFloatValue`, `parseFloatError`)
are `opaque` functions of their arguments, as `sprintfText` is.

| Go | Model |
|---|---|
| `float64(x)` for an integer `x`, `float32(x)` | `Int64.toFloat`, `UInt64.toFloat`, `Int64.toFloat32`, `UInt64.toFloat32` |
| `int(f)`, `int64(f)`, `int32(f)`, …, `uint8(f)` | `floatToInt`, `floatToInt32`, `floatToInt16`, `floatToInt8`, `floatToUInt64`, `floatToUInt32`, `floatToUInt16`, `floatToUInt8` (exact if the value fits; for a value out of range, or NaN, Go gives a value that depends on the machine, and the model does not know it: `floatOutInt64 f` and the others are `opaque`) |
| `float64(f32)`, `float32(f64)` | `Float32.toFloat`, `Float.toFloat32` |
| `math.IsNaN(f)`, `math.IsInf(f, sign)`, `math.Inf(sign)`, `math.NaN()` | `Std.mathIsNaN`, `Std.mathIsInf`, `Std.mathInf`, `Std.mathNaN` |
| `math.Abs(f)`, `math.Floor(f)`, `math.Ceil(f)`, `math.Sqrt(f)` | `Std.mathAbs`, `Std.mathFloor`, `Std.mathCeil`, `Std.mathSqrt` |
| `math.Trunc(f)`, `math.Round(f)`, `math.Mod(x, y)`, `math.Max(x, y)`, `math.Min(x, y)` | `Std.mathTrunc`, `Std.mathRound`, `Std.mathMod`, `Std.mathMax`, `Std.mathMin` (exact: the same value as Go) |
| `math.Float64bits(f)`, `math.Float64frombits(b)`, `math.Float32bits(f)`, `math.Float32frombits(b)` | `Std.mathFloat64bits`, `Std.mathFloat64frombits`, `Std.mathFloat32bits`, `Std.mathFloat32frombits` (exact: the IEEE 754 bits) |
| `math.Sin(x)`, `math.Cos(x)`, `math.Cbrt(x)`, `math.Hypot(x, y)` | `Std.mathSin`, `Std.mathCos`, `Std.mathCbrt`, `Std.mathHypot` (opaque values) |
| `math.Pow(x, y)`, `math.Exp(x)`, `math.Log(x)`, `math.Log2(x)`, `math.Log10(x)` | `Std.mathPow`, `Std.mathExp`, `Std.mathLog`, `Std.mathLog2`, `Std.mathLog10` (`opaque` values: see below) |
| `strconv.FormatFloat(f, fmt, prec, bitSize)` | `Std.strconvFormatFloat` |
| `strconv.ParseFloat(s, bitSize)` | `Std.strconvParseFloat` |
-/
import Go2Lean.Strings
import Go2Lean.Slice

open Std.WP

namespace Go2Lean

/-- A float as text for the differential test and for the arguments of `fmt`
functions: its bits (every NaN is "NaN"), so two different floats have
different text. -/
instance : GoShow Float := ⟨fun f => if f.isNaN then "NaN" else toString f.toBits⟩

instance : GoShow Float32 := ⟨fun f => if f.isNaN then "NaN" else toString f.toBits⟩

/-! Go `T(f)` for a float `f` and an integer type `T` (issue #145). Go discards the
fraction (truncation toward zero). If the result does not fit in `T`, or `f` is NaN or
an infinity, the Go spec says that the value depends on the implementation: `amd64`
gives `MinInt64` for `int64(f)` and `arm64` the nearest value of the type, and the
compiler can fold a conversion of a value that it knows on the machine that builds
the program. So the model does not know that value: it is `floatOutInt64 f` (and the
others), an `opaque` function of `f` and the type. A float `f32` is converted as
`Float32.toFloat f32`, which is exact. The compiled code of each `floatOut…` is a
`placeholder` that gives what the machine that runs it gives: `arm64Int64` and the
others on `arm64` (`System.Platform.target`), else `amd64Int64` and the others. So the
differential test compares the model with Go on `amd64` and on `arm64`, and
`go2lean refute` does not decide with it. -/

/-- What `amd64` gives for `int64(f)` (the instruction `CVTTSD2SQ`): `MinInt64` for NaN
and for a value out of range. Only for the compiled code of `floatOutInt64`. -/
def amd64Int64 (f : Float) : Int64 :=
  if f ≥ -9223372036854775808.0 ∧ f < 9223372036854775808.0 then f.toInt64 else Int64.minValue

/-- What `amd64` gives for `int32(f)` (`CVTTSD2SL`): `MinInt32` for NaN and for a value
out of range. Go converts to `int16`, `int8`, `uint16` and `uint8` through it. -/
def amd64Int32 (f : Float) : Int32 :=
  if f > -2147483649.0 ∧ f < 2147483648.0 then f.toInt32 else Int32.minValue

/-- What `amd64` gives for `uint64(f)`: `int64(f)` below 2^63, and `int64(f - 2^63)` with
the high bit set from 2^63 (also for NaN). Go converts to `uint32` through `int64(f)`. -/
def amd64UInt64 (f : Float) : UInt64 :=
  if f < 9223372036854775808.0 then (amd64Int64 f).toUInt64
  else (amd64Int64 (f - 9223372036854775808.0)).toUInt64 ||| 0x8000000000000000

/-- What `arm64` gives for `int64(f)` (the instruction `FCVTZS`): 0 for NaN, and the
nearest `int64` for a value out of range. Only for the compiled code of `floatOutInt64`. -/
def arm64Int64 (f : Float) : Int64 :=
  if f.isNaN then 0
  else if f < -9223372036854775808.0 then Int64.minValue
  else if f ≥ 9223372036854775808.0 then Int64.maxValue
  else f.toInt64

/-- What `arm64` gives for `int32(f)` (`FCVTZS` to a 32-bit register): 0 for NaN, and the
nearest `int32` for a value out of range. Go converts to `int16`, `int8`, `uint16` and
`uint8` through it. -/
def arm64Int32 (f : Float) : Int32 :=
  if f.isNaN then 0
  else if f ≤ -2147483649.0 then Int32.minValue
  else if f ≥ 2147483648.0 then Int32.maxValue
  else f.toInt32

/-- What `arm64` gives for `uint64(f)` (`FCVTZU`): 0 for NaN and for a negative value,
and `MaxUint64` from 2^64. Go converts to `uint32` through `int64(f)` (`arm64Int64`). -/
def arm64UInt64 (f : Float) : UInt64 :=
  if f.isNaN ∨ f < 0.0 then 0
  else if f ≥ 18446744073709551616.0 then UInt64.ofNat (2 ^ 64 - 1)
  else f.toUInt64

/-- The compiled code runs on `arm64` (the target of the Lean runtime). Only for the
compiled stand-ins of `floatOutInt64` and the others: a proof cannot open them. -/
def onArm64 : Bool :=
  System.Platform.target.startsWith "aarch64" || System.Platform.target.startsWith "arm64"

/-- `int64(f)` on the machine that runs the compiled code. -/
def machineInt64 (f : Float) : Int64 := if onArm64 then arm64Int64 f else amd64Int64 f

/-- `int32(f)` on the machine that runs the compiled code. -/
def machineInt32 (f : Float) : Int32 := if onArm64 then arm64Int32 f else amd64Int32 f

/-- `int64(f)` (and `int(f)`) out of range or NaN: a value that the model does not know. -/
opaque floatOutInt64 : Float → Int64 := fun f => placeholder "floatOutInt64" fun _ => machineInt64 f
/-- `int32(f)` out of range or NaN: a value that the model does not know. -/
opaque floatOutInt32 : Float → Int32 := fun f => placeholder "floatOutInt32" fun _ => machineInt32 f
/-- `int16(f)` out of range or NaN: a value that the model does not know. -/
opaque floatOutInt16 : Float → Int16 := fun f => placeholder "floatOutInt16" fun _ => (conv (machineInt32 f) : Int16)
/-- `int8(f)` out of range or NaN: a value that the model does not know. -/
opaque floatOutInt8 : Float → Int8 := fun f => placeholder "floatOutInt8" fun _ => (conv (machineInt32 f) : Int8)
/-- `uint64(f)` (and `uint(f)`) out of range or NaN: a value that the model does not know. -/
opaque floatOutUInt64 : Float → UInt64 := fun f => placeholder "floatOutUInt64" fun _ => if onArm64 then arm64UInt64 f else amd64UInt64 f
/-- `uint32(f)` out of range or NaN: a value that the model does not know. -/
opaque floatOutUInt32 : Float → UInt32 := fun f => placeholder "floatOutUInt32" fun _ => (conv (machineInt64 f) : UInt32)
/-- `uint16(f)` out of range or NaN: a value that the model does not know. -/
opaque floatOutUInt16 : Float → UInt16 := fun f => placeholder "floatOutUInt16" fun _ => (conv (machineInt32 f) : UInt16)
/-- `uint8(f)` out of range or NaN: a value that the model does not know. -/
opaque floatOutUInt8 : Float → UInt8 := fun f => placeholder "floatOutUInt8" fun _ => (conv (machineInt32 f) : UInt8)

/-- Go `int64(f)` and `int(f)`: `f` truncated toward zero if it fits (from -2^63 to
2^63 - 1), else `floatOutInt64 f`. -/
def floatToInt (f : Float) : Int64 :=
  if f ≥ -9223372036854775808.0 ∧ f < 9223372036854775808.0 then f.toInt64 else floatOutInt64 f

/-- Go `int32(f)`: `f` truncated toward zero if it fits, else `floatOutInt32 f`. -/
def floatToInt32 (f : Float) : Int32 :=
  if f > -2147483649.0 ∧ f < 2147483648.0 then f.toInt32 else floatOutInt32 f

/-- Go `int16(f)`: `f` truncated toward zero if it fits, else `floatOutInt16 f`. -/
def floatToInt16 (f : Float) : Int16 :=
  if f > -32769.0 ∧ f < 32768.0 then f.toInt16 else floatOutInt16 f

/-- Go `int8(f)`: `f` truncated toward zero if it fits, else `floatOutInt8 f`. -/
def floatToInt8 (f : Float) : Int8 :=
  if f > -129.0 ∧ f < 128.0 then f.toInt8 else floatOutInt8 f

/-- Go `uint64(f)` and `uint(f)`: `f` truncated toward zero if it fits (from 0 to
2^64 - 1; a value above -1 truncates to 0), else `floatOutUInt64 f`. -/
def floatToUInt64 (f : Float) : UInt64 :=
  if f > -1.0 ∧ f < 18446744073709551616.0 then f.toUInt64 else floatOutUInt64 f

/-- Go `uint32(f)`: `f` truncated toward zero if it fits, else `floatOutUInt32 f`. -/
def floatToUInt32 (f : Float) : UInt32 :=
  if f > -1.0 ∧ f < 4294967296.0 then f.toUInt32 else floatOutUInt32 f

/-- Go `uint16(f)`: `f` truncated toward zero if it fits, else `floatOutUInt16 f`. -/
def floatToUInt16 (f : Float) : UInt16 :=
  if f > -1.0 ∧ f < 65536.0 then f.toUInt16 else floatOutUInt16 f

/-- Go `uint8(f)`: `f` truncated toward zero if it fits, else `floatOutUInt8 f`. -/
def floatToUInt8 (f : Float) : UInt8 :=
  if f > -1.0 ∧ f < 256.0 then f.toUInt8 else floatOutUInt8 f

/-- Go `x == y` on floats: false if one is NaN, and `0 == -0`. -/
abbrev floatEq (a b : Float) : Bool := a == b

/-- The text of `strconv.FormatFloat(f, fmt, prec, bitSize)`. -/
opaque formatFloatText : Float → UInt8 → Int64 → Int64 → GoString := fun _ _ _ _ => placeholder "formatFloatText" fun _ => unknownText

/-- The value that `strconv.ParseFloat(s, bitSize)` gives. -/
opaque parseFloatValue : GoString → Int64 → Float := fun _ _ => placeholder "parseFloatValue" fun _ => 0.0

/-- The error that `strconv.ParseFloat(s, bitSize)` gives. -/
opaque parseFloatError : GoString → Int64 → Option Err := fun _ _ => placeholder "parseFloatError" fun _ => none

/-- The value of `math.Pow(x, y)`. Go computes `Pow`, `Exp` and `Log` in its own code
(`Exp` in assembly on `amd64`), and its result can differ from the C library in
the last bit, so the model does not claim a value: the value is `opaque` (the
compiled model uses the C library, which is not always the Go result in the last bit).
So `examples/mathfuncs` has these functions in a file that `run-diff` does not run. -/
opaque powValue : Float → Float → Float := fun x y => placeholder "powValue" fun _ => x.pow y

/-- The value of `math.Exp(x)`: `opaque`, see `powValue`. -/
opaque expValue : Float → Float := fun x => placeholder "expValue" fun _ => x.exp

/-- The value of `math.Log(x)`: `opaque`, see `powValue`. -/
opaque logValue : Float → Float := fun x => placeholder "logValue" fun _ => x.log

/-- The value of `math.Log2(x)`: `opaque`, see `powValue`. -/
opaque log2Value : Float → Float := fun x => placeholder "log2Value" fun _ => x.log2

/-- The value of `math.Sin(x)`: `opaque`, see `powValue`. -/
opaque sinValue : Float → Float := fun x => placeholder "sinValue" fun _ => x.sin

/-- The value of `math.Cos(x)`: `opaque`, see `powValue`. -/
opaque cosValue : Float → Float := fun x => placeholder "cosValue" fun _ => x.cos

/-- The value of `math.Cbrt(x)`: `opaque`, see `powValue`. -/
opaque cbrtValue : Float → Float := fun x => placeholder "cbrtValue" fun _ => x.cbrt

/-- The value of `math.Hypot(x, y)`: `opaque`, see `powValue`. Lean has no `hypot`,
so the compiled stand-in is a square root of the sum of squares. -/
opaque hypotValue : Float → Float → Float := fun x y => placeholder "hypotValue" fun _ => (x * x + y * y).sqrt

/-- The value of `math.Log10(x)`: `opaque`, see `powValue`. -/
opaque log10Value : Float → Float := fun x => placeholder "log10Value" fun _ => x.log10

/-- Whether the sign bit of `x` is set (`math.Signbit`). -/
def floatSignbit (x : Float) : Bool := (x.toBits >>> 63) != 0

/-- `math.Trunc(x)`: `x` without its fraction (toward zero). -/
def floatTrunc (x : Float) : Float :=
  if x.isNaN || x.isInf then x else if x < 0.0 then x.ceil else x.floor

/-- `math.Mod(x, y)`: the remainder of `x / y` with the sign of `x`, computed exactly with
integers on the mantissas (the result of `fmod` is exact, and Go gives the same). -/
def floatMod (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0.0 then 0.0 / 0.0
  else if y.isInf || x == 0.0 then x
  else
    let (mx, ex) := x.abs.frExp
    let (my, ey) := y.abs.frExp
    let nx := (mx * 9007199254740992.0).toUInt64.toNat
    let ny := (my * 9007199254740992.0).toUInt64.toNat
    let ex := ex - 53
    let ey := ey - 53
    let m := min ex ey
    let r : Nat := (nx * 2 ^ (ex - m).toNat) % (ny * 2 ^ (ey - m).toNat)
    let rf := Float.scaleB (Float.ofNat r) m
    if x < 0.0 then -rf else rf

/-- `math.Max(x, y)`: `+Inf` if one is `+Inf`, else NaN if one is NaN, and `+0` for `+0` and `-0`. -/
def floatMax (x y : Float) : Float :=
  if x == 1.0 / 0.0 || y == 1.0 / 0.0 then 1.0 / 0.0
  else if x.isNaN || y.isNaN then 0.0 / 0.0
  else if x == 0.0 && x == y then (if floatSignbit x then y else x)
  else if x > y then x else y

/-- `math.Min(x, y)`: `-Inf` if one is `-Inf`, else NaN if one is NaN, and `-0` for `+0` and `-0`. -/
def floatMin (x y : Float) : Float :=
  if x == -1.0 / 0.0 || y == -1.0 / 0.0 then -1.0 / 0.0
  else if x.isNaN || y.isNaN then 0.0 / 0.0
  else if x == 0.0 && x == y then (if floatSignbit x then x else y)
  else if x < y then x else y

namespace Std

/-- Go `math.Trunc(x)`. -/
def mathTrunc (x : Float) : GoM Float := pure (floatTrunc x)

@[spec] theorem mathTrunc_spec (x : Float) : ⦃ True ⦄ mathTrunc x ⦃ fun r => r = floatTrunc x ⦄ := by
  vcgen [mathTrunc]

/-- Go `math.Round(x)`: half away from zero. -/
def mathRound (x : Float) : GoM Float := pure (x.round)

@[spec] theorem mathRound_spec (x : Float) : ⦃ True ⦄ mathRound x ⦃ fun r => r = x.round ⦄ := by
  vcgen [mathRound]

/-- Go `math.Mod(x, y)`. -/
def mathMod (x y : Float) : GoM Float := pure (floatMod x y)

@[spec] theorem mathMod_spec (x y : Float) : ⦃ True ⦄ mathMod x y ⦃ fun r => r = floatMod x y ⦄ := by
  vcgen [mathMod]

/-- Go `math.Max(x, y)`. -/
def mathMax (x y : Float) : GoM Float := pure (floatMax x y)

@[spec] theorem mathMax_spec (x y : Float) : ⦃ True ⦄ mathMax x y ⦃ fun r => r = floatMax x y ⦄ := by
  vcgen [mathMax]

/-- Go `math.Min(x, y)`. -/
def mathMin (x y : Float) : GoM Float := pure (floatMin x y)

@[spec] theorem mathMin_spec (x y : Float) : ⦃ True ⦄ mathMin x y ⦃ fun r => r = floatMin x y ⦄ := by
  vcgen [mathMin]

/-- Go `math.Float64bits(x)`: the IEEE 754 bit pattern of `x`. -/
def mathFloat64bits (x : Float) : GoM UInt64 := pure x.toBits

@[spec] theorem mathFloat64bits_spec (x : Float) : ⦃ True ⦄ mathFloat64bits x ⦃ fun r => r = x.toBits ⦄ := by
  vcgen [mathFloat64bits]

/-- Go `math.Float64frombits(b)`. -/
def mathFloat64frombits (b : UInt64) : GoM Float := pure (Float.ofBits b)

@[spec] theorem mathFloat64frombits_spec (b : UInt64) : ⦃ True ⦄ mathFloat64frombits b ⦃ fun r => r = Float.ofBits b ⦄ := by
  vcgen [mathFloat64frombits]

/-- Go `math.Float32bits(x)`. -/
def mathFloat32bits (x : Float32) : GoM UInt32 := pure x.toBits

@[spec] theorem mathFloat32bits_spec (x : Float32) : ⦃ True ⦄ mathFloat32bits x ⦃ fun r => r = x.toBits ⦄ := by
  vcgen [mathFloat32bits]

/-- Go `math.Float32frombits(b)`. -/
def mathFloat32frombits (b : UInt32) : GoM Float32 := pure (Float32.ofBits b)

@[spec] theorem mathFloat32frombits_spec (b : UInt32) : ⦃ True ⦄ mathFloat32frombits b ⦃ fun r => r = Float32.ofBits b ⦄ := by
  vcgen [mathFloat32frombits]

/-- Go `math.Pow(x, y)`. -/
def mathPow (x y : Float) : GoM Float := pure (powValue x y)

@[spec] theorem mathPow_spec (x y : Float) : ⦃ True ⦄ mathPow x y ⦃ fun r => r = powValue x y ⦄ := by
  vcgen [mathPow]

/-- Go `math.Exp(x)`. -/
def mathExp (x : Float) : GoM Float := pure (expValue x)

@[spec] theorem mathExp_spec (x : Float) : ⦃ True ⦄ mathExp x ⦃ fun r => r = expValue x ⦄ := by
  vcgen [mathExp]

/-- Go `math.Log(x)`. -/
def mathLog (x : Float) : GoM Float := pure (logValue x)

@[spec] theorem mathLog_spec (x : Float) : ⦃ True ⦄ mathLog x ⦃ fun r => r = logValue x ⦄ := by
  vcgen [mathLog]

/-- Go `math.Log2(x)`. -/
def mathLog2 (x : Float) : GoM Float := pure (log2Value x)

@[spec] theorem mathLog2_spec (x : Float) : ⦃ True ⦄ mathLog2 x ⦃ fun r => r = log2Value x ⦄ := by
  vcgen [mathLog2]

/-- Go `math.Sin(x)`. -/
def mathSin (x : Float) : GoM Float := pure (sinValue x)

@[spec] theorem mathSin_spec (x : Float) : ⦃ True ⦄ mathSin x ⦃ fun r => r = sinValue x ⦄ := by
  vcgen [mathSin]

/-- Go `math.Cos(x)`. -/
def mathCos (x : Float) : GoM Float := pure (cosValue x)

@[spec] theorem mathCos_spec (x : Float) : ⦃ True ⦄ mathCos x ⦃ fun r => r = cosValue x ⦄ := by
  vcgen [mathCos]

/-- Go `math.Cbrt(x)`. -/
def mathCbrt (x : Float) : GoM Float := pure (cbrtValue x)

@[spec] theorem mathCbrt_spec (x : Float) : ⦃ True ⦄ mathCbrt x ⦃ fun r => r = cbrtValue x ⦄ := by
  vcgen [mathCbrt]

/-- Go `math.Hypot(x, y)`. -/
def mathHypot (x y : Float) : GoM Float := pure (hypotValue x y)

@[spec] theorem mathHypot_spec (x y : Float) : ⦃ True ⦄ mathHypot x y ⦃ fun r => r = hypotValue x y ⦄ := by
  vcgen [mathHypot]

/-- Go `math.Log10(x)`. -/
def mathLog10 (x : Float) : GoM Float := pure (log10Value x)

@[spec] theorem mathLog10_spec (x : Float) : ⦃ True ⦄ mathLog10 x ⦃ fun r => r = log10Value x ⦄ := by
  vcgen [mathLog10]

/-- Go `math.Abs(x)`. -/
def mathAbs (x : Float) : GoM Float := pure x.abs

@[spec] theorem mathAbs_spec (x : Float) : ⦃ True ⦄ mathAbs x ⦃ fun r => r = x.abs ⦄ := by
  vcgen [mathAbs]

/-- Go `math.Floor(x)`. -/
def mathFloor (x : Float) : GoM Float := pure x.floor

@[spec] theorem mathFloor_spec (x : Float) : ⦃ True ⦄ mathFloor x ⦃ fun r => r = x.floor ⦄ := by
  vcgen [mathFloor]

/-- Go `math.Ceil(x)`. -/
def mathCeil (x : Float) : GoM Float := pure x.ceil

@[spec] theorem mathCeil_spec (x : Float) : ⦃ True ⦄ mathCeil x ⦃ fun r => r = x.ceil ⦄ := by
  vcgen [mathCeil]

/-- Go `math.Sqrt(x)`. -/
def mathSqrt (x : Float) : GoM Float := pure x.sqrt

@[spec] theorem mathSqrt_spec (x : Float) : ⦃ True ⦄ mathSqrt x ⦃ fun r => r = x.sqrt ⦄ := by
  vcgen [mathSqrt]

/-- Go `math.IsNaN(x)`. -/
def mathIsNaN (x : Float) : GoM Bool := pure x.isNaN

@[spec] theorem mathIsNaN_spec (x : Float) : ⦃ True ⦄ mathIsNaN x ⦃ fun r => r = x.isNaN ⦄ := by
  vcgen [mathIsNaN]

/-- Go `math.IsInf(x, sign)`: `+Inf` if `sign > 0`, `-Inf` if `sign < 0`, either if `sign = 0`. -/
def mathIsInf (x : Float) (sign : Int64) : GoM Bool :=
  pure (if sign > 0 then x == (1.0 / 0.0) else if sign < 0 then x == (-1.0 / 0.0) else x.isInf)

@[spec] theorem mathIsInf_spec (x : Float) (sign : Int64) :
    ⦃ True ⦄ mathIsInf x sign
    ⦃ fun r => r = (if sign > 0 then x == (1.0 / 0.0) else if sign < 0 then x == (-1.0 / 0.0) else x.isInf) ⦄ := by
  vcgen [mathIsInf]

/-- Go `math.Inf(sign)`: `+Inf` if `sign >= 0`, else `-Inf`. -/
def mathInf (sign : Int64) : GoM Float := pure (if sign >= 0 then 1.0 / 0.0 else -1.0 / 0.0)

@[spec] theorem mathInf_spec (sign : Int64) :
    ⦃ True ⦄ mathInf sign ⦃ fun r => r = (if sign >= 0 then 1.0 / 0.0 else -1.0 / 0.0) ⦄ := by
  vcgen [mathInf]

/-- Go `math.NaN()`. -/
def mathNaN : GoM Float := pure (0.0 / 0.0)

@[spec] theorem mathNaN_spec : ⦃ True ⦄ mathNaN ⦃ fun r => r = 0.0 / 0.0 ⦄ := by
  vcgen [mathNaN]

/-- Go `strconv.FormatFloat(f, fmt, prec, bitSize)`. It panics if `bitSize` is not 32 or 64. -/
def strconvFormatFloat (f : Float) (fmt : UInt8) (prec : Int64) (bitSize : Int64) : GoM GoString :=
  if bitSize == 32 || bitSize == 64 then pure (formatFloatText f fmt prec bitSize)
  else throw (.panic "strconv: illegal AppendFloat/FormatFloat bitSize")

@[spec] theorem strconvFormatFloat_spec (f : Float) (fmt : UInt8) (prec : Int64) (bitSize : Int64) :
    ⦃ bitSize.toInt = 32 ∨ bitSize.toInt = 64 ⦄ strconvFormatFloat f fmt prec bitSize
    ⦃ fun r => r = formatFloatText f fmt prec bitSize ⦄ := by
  vcgen [strconvFormatFloat]
  all_goals first
    | rfl
    | (rename_i h h2
       rcases h with h | h
       · exact (h2 (by simp [Int64.toInt_inj.mp (by simpa using h : bitSize.toInt = (32 : Int64).toInt)])).elim
       · exact (h2 (by simp [Int64.toInt_inj.mp (by simpa using h : bitSize.toInt = (64 : Int64).toInt)])).elim)

/-- Go `strconv.ParseFloat(s, bitSize)`. -/
def strconvParseFloat (s : GoString) (bitSize : Int64) : GoM (Float × Option Err) :=
  pure (parseFloatValue s bitSize, parseFloatError s bitSize)

@[spec] theorem strconvParseFloat_spec (s : GoString) (bitSize : Int64) :
    ⦃ True ⦄ strconvParseFloat s bitSize
    ⦃ fun (v, e) => v = parseFloatValue s bitSize ∧ e = parseFloatError s bitSize ⦄ := by
  vcgen [strconvParseFloat]

end Std

end Go2Lean
