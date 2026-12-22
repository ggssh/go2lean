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
Status: exact for conversions in range and havoc for machine-dependent
integer conversions outside the range, including NaNs.
[Go 1.24.11, doc/go_spec.html:5610–5643](https://github.com/golang/go/blob/go1.24.11/doc/go_spec.html#L5610-L5643)
The math statuses below identify NaNs as a single float value. Reading
their sign or payload requires a fresh opaque observation.

| Go | Model |
|---|---|
| `float64(x)` for an integer `x`, `float32(x)` | `Int64.toFloat`, `UInt64.toFloat`, `Int64.toFloat32`, `UInt64.toFloat32` |
| `int(f)`, `int64(f)`, `int32(f)`, …, `uint8(f)` | `floatToInt`, `floatToInt32`, `floatToInt16`, `floatToInt8`, `floatToUInt64`, `floatToUInt32`, `floatToUInt16`, `floatToUInt8` (exact if the value fits; for a value out of range, or NaN, Go gives a value that depends on the machine, and the model does not know it: `floatOutInt64 f` and the others are `opaque`) |
| `float64(f32)`, `float32(f64)` | `Float32.toFloat`, `Float.toFloat32` |
| `math.IsNaN(f)`, `math.IsInf(f, sign)`, `math.Inf(sign)`, `math.NaN()` | `Std.mathIsNaN`, `Std.mathIsInf`, `Std.mathInf`, `Std.mathNaN` |
| `math.Abs(f)`, `math.Floor(f)`, `math.Ceil(f)`, `math.Sqrt(f)` | `Std.mathAbs`, `Std.mathFloor`, `Std.mathCeil`, `Std.mathSqrt` |
| `math.Trunc(f)`, `math.Round(f)`, `math.Mod(x, y)`, `math.Max(x, y)`, `math.Min(x, y)` | `Std.mathTrunc`, `Std.mathRound`, `Std.mathMod`, `Std.mathMax`, `Std.mathMin` (exact: the same value as Go) |
| `math.Float64bits(f)`, `math.Float64frombits(b)`, `math.Float32bits(f)`, `math.Float32frombits(b)` | `Std.mathFloat64bits`, `Std.mathFloat64frombits`, `Std.mathFloat32bits`, `Std.mathFloat32frombits` (exact outside NaN, see #337) |
| `math.Sin(x)`, `math.Cos(x)`, `math.Cbrt(x)`, `math.Hypot(x, y)` | `Std.mathSin`, `Std.mathCos`, `Std.mathCbrt`, `Std.mathHypot` (opaque values) |
| `math.Tan`, `Asin`, `Acos`, `Atan`, `Atan2`, `Sinh`, `Cosh`, `Tanh`, `Exp2`, `Expm1`, `Log1p` | `Std.mathTan` and the others (opaque values) |
| `math.Signbit(x)`, `math.Copysign(x, s)` | `Std.mathSignbit`, `Std.mathCopysign` (exact for a non-NaN sign source) |
| `math.Frexp(f)`, `math.Ldexp(frac, exp)`, `math.Modf(f)` | `Std.mathFrexp`, `Std.mathLdexp`, `Std.mathModf` (exact: ports of the Go code with the bit patterns) |
| `math.Nextafter(x, y)`, `math.Dim(x, y)`, `math.Logb(x)`, `math.Ilogb(x)` | `Std.mathNextafter`, `Std.mathDim`, `Std.mathLogb`, `Std.mathIlogb` (exact: ports of the Go code) |
| `math.Remainder(x, y)`, `math.FMA(x, y, z)` | `Std.mathRemainder` (exact: a port of the Go code), `Std.mathFMA` (exact: the sum, rounded once) |
| `math.Pow10(n)`, `math.RoundToEven(x)`, `math.Nextafter32(x, y)` | `Std.mathPow10`, `Std.mathRoundToEven`, `Std.mathNextafter32` (exact: ports of the Go code) |
| `math.Asinh`, `Acosh`, `Atanh`, `Sincos`, `Lgamma`, `Erfinv`, `Erfcinv`, `J0`, `J1`, `Jn`, `Y0`, `Y1`, `Yn` | `Std.mathAsinh` and the others (opaque values) |
| `math.Erf(x)`, `math.Erfc(x)`, `math.Gamma(x)` | `Std.mathErf`, `Std.mathErfc`, `Std.mathGamma` (opaque values) |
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
opaque formatFloatText : Float → UInt8 → Int64 → Int64 → GoString := fun a0 a1 a2 a3 => placeholderOn "formatFloatText" (a0, a1, a2, a3) fun _ => unknownText

/-- The value that `strconv.ParseFloat(s, bitSize)` gives. -/
opaque parseFloatValue : GoString → Int64 → Float := fun a0 a1 => placeholderOn "parseFloatValue" (a0, a1) fun _ => 0.0

/-- The error of `strconv.ParseFloat` outside the decimal case handled below. -/
opaque parseFloatError : GoString → Int64 → Option Err := fun a0 a1 => placeholderOn "parseFloatError" (a0, a1) fun _ => none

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

/-- The value of `math.Tan(x)`: `opaque`, see `powValue`. -/
opaque tanValue : Float → Float := fun x => placeholder "tanValue" fun _ => x.tan

/-- The value of `math.Asin(x)`: `opaque`, see `powValue`. -/
opaque asinValue : Float → Float := fun x => placeholder "asinValue" fun _ => x.asin

/-- The value of `math.Acos(x)`: `opaque`, see `powValue`. -/
opaque acosValue : Float → Float := fun x => placeholder "acosValue" fun _ => x.acos

/-- The value of `math.Atan(x)`: `opaque`, see `powValue`. -/
opaque atanValue : Float → Float := fun x => placeholder "atanValue" fun _ => x.atan

/-- The value of `math.Atan2(y, x)`: `opaque`, see `powValue`. -/
opaque atan2Value : Float → Float → Float := fun y x => placeholder "atan2Value" fun _ => y.atan2 x

/-- The value of `math.Sinh(x)`: `opaque`, see `powValue`. -/
opaque sinhValue : Float → Float := fun x => placeholder "sinhValue" fun _ => x.sinh

/-- The value of `math.Cosh(x)`: `opaque`, see `powValue`. -/
opaque coshValue : Float → Float := fun x => placeholder "coshValue" fun _ => x.cosh

/-- The value of `math.Tanh(x)`: `opaque`, see `powValue`. -/
opaque tanhValue : Float → Float := fun x => placeholder "tanhValue" fun _ => x.tanh

/-- The value of `math.Exp2(x)`: `opaque`, see `powValue`. -/
opaque exp2Value : Float → Float := fun x => placeholder "exp2Value" fun _ => x.exp2

/-- The value of `math.Expm1(x)`: `opaque`, see `powValue`. Lean has no `expm1`, so
the compiled stand-in is `exp x - 1`, which is less exact near 0. -/
opaque expm1Value : Float → Float := fun x => placeholder "expm1Value" fun _ => x.exp - 1.0

/-- The value of `math.Erf(x)`: `opaque`, see `powValue`. Lean has no `erf`, so the
compiled stand-in is NaN, and `run-diff` does not compare it. -/
opaque erfValue : Float → Float := fun a0 => placeholderOn "erfValue" a0 fun _ => 0.0 / 0.0

/-- The value of `math.Erfc(x)`: `opaque`, see `erfValue`. -/
opaque erfcValue : Float → Float := fun a0 => placeholderOn "erfcValue" a0 fun _ => 0.0 / 0.0

/-- The value of `math.Gamma(x)`: `opaque`, see `erfValue`. -/
opaque gammaValue : Float → Float := fun a0 => placeholderOn "gammaValue" a0 fun _ => 0.0 / 0.0

/-- The value of `math.Log1p(x)`: `opaque`, see `powValue`. Lean has no `log1p`, so
the compiled stand-in is `log (1 + x)`, which is less exact near 0. -/
opaque log1pValue : Float → Float := fun x => placeholder "log1pValue" fun _ => (1.0 + x).log

/-- The values of `math.Asinh`, `Acosh` and `Atanh`, which the model does not know. -/
opaque asinhValue : Float → Float := fun x => placeholder "asinhValue" fun _ => x.asinh
opaque acoshValue : Float → Float := fun x => placeholder "acoshValue" fun _ => x.acosh
opaque atanhValue : Float → Float := fun x => placeholder "atanhValue" fun _ => x.atanh

/-- The values of `math.Sincos(x)` (Go computes them with its own code, not with `Sin` and
`Cos`), which the model does not know. -/
opaque sincosValue : Float → Float × Float := fun x => placeholder "sincosValue" fun _ => (x.sin, x.cos)

/-- The values of `math.Lgamma(x)` (the logarithm of `|Γ(x)|` and the sign of `Γ(x)`),
`Erfinv`, `Erfcinv` and the Bessel functions `J0`, `J1`, `Jn`, `Y0`, `Y1` and `Yn`, which
the model does not know. -/
opaque lgammaValue : Float → Float × Int64 := fun a0 => placeholderOn "lgammaValue" a0 fun _ => (0.0 / 0.0, 1)
opaque erfinvValue : Float → Float := fun a0 => placeholderOn "erfinvValue" a0 fun _ => 0.0 / 0.0
opaque erfcinvValue : Float → Float := fun a0 => placeholderOn "erfcinvValue" a0 fun _ => 0.0 / 0.0
opaque j0Value : Float → Float := fun a0 => placeholderOn "j0Value" a0 fun _ => 0.0 / 0.0
opaque j1Value : Float → Float := fun a0 => placeholderOn "j1Value" a0 fun _ => 0.0 / 0.0
opaque jnValue : Int64 → Float → Float := fun a0 a1 => placeholderOn "jnValue" (a0, a1) fun _ => 0.0 / 0.0
opaque y0Value : Float → Float := fun a0 => placeholderOn "y0Value" a0 fun _ => 0.0 / 0.0
opaque y1Value : Float → Float := fun a0 => placeholderOn "y1Value" a0 fun _ => 0.0 / 0.0
opaque ynValue : Int64 → Float → Float := fun a0 a1 => placeholderOn "ynValue" (a0, a1) fun _ => 0.0 / 0.0

/-- Whether the sign bit of `x` is set (`math.Signbit`). -/
def floatSignbit (x : Float) : Bool := (x.toBits >>> 63) != 0

/-- Go's `normalize` in package `math`: a subnormal `x` times `2^52`, and `-52`. -/
def floatNormalize (x : Float) : Float × Int64 :=
  if x.abs < Float.ofBits 0x0010000000000000 then (x * Float.ofBits 0x4330000000000000, -52) else (x, 0)

/-- The biased exponent of `x`: bits 52 to 62. -/
def floatExpBits (x : Float) : UInt64 := (x.toBits >>> 52) &&& 0x7FF

/-- `math.Frexp(f)`: a port of Go's `frexp` with the bit patterns, so the same
value as Go, also for `±0`, the infinities and NaN (`f` and `0`). -/
def floatFrexp (f : Float) : Float × Int64 :=
  if f == 0.0 || f.isInf || f.isNaN then (f, 0) else
  let (f, e) := floatNormalize f
  let x := f.toBits
  (Float.ofBits ((x &&& ~~~((0x7FF : UInt64) <<< 52)) ||| ((1022 : UInt64) <<< 52)),
   e + (floatExpBits f).toInt64 - 1023 + 1)

/-- `math.Ldexp(frac, exp)`: a port of Go's `ldexp` with the bit patterns and the
`int` arithmetic of Go (which wraps for an `exp` near the limits of `int`). The one
rounding, for a subnormal result, is a multiplication by `2^-53`, as in Go. -/
def floatLdexp (frac : Float) (exp : Int64) : Float :=
  if frac == 0.0 || frac.isInf || frac.isNaN then frac else
  let (f, e) := floatNormalize frac
  let x := f.toBits
  let exp := exp + e + (floatExpBits f).toInt64 - 1023
  if exp < -1075 then Float.ofBits (x &&& 0x8000000000000000)
  else if exp > 1023 then (if f < 0.0 then -1.0 / 0.0 else 1.0 / 0.0)
  else
    let (exp, m) := if exp < -1022 then (exp + 53, Float.ofBits 0x3CA0000000000000) else (exp, 1.0)
    m * Float.ofBits ((x &&& ~~~((0x7FF : UInt64) <<< 52)) ||| ((exp + 1023).toUInt64 <<< 52))

/-- `math.Nextafter(x, y)`: the next float after `x` toward `y`, a port of Go's code
with the bit patterns. -/
def floatNextafter (x y : Float) : Float :=
  if x.isNaN || y.isNaN then 0.0 / 0.0
  else if x == y then x
  else if x == 0.0 then Float.ofBits (1 ||| (y.toBits &&& 0x8000000000000000))
  else if (y > x) == (x > 0.0) then Float.ofBits (x.toBits + 1)
  else Float.ofBits (x.toBits - 1)

/-- `math.Dim(x, y)`: `x - y` if it is above 0, else 0 (so NaN for a NaN). -/
def floatDim (x y : Float) : Float :=
  let v := x - y
  if v <= 0.0 then 0.0 else v

/-- Go's `ilogb` for a finite `x` that is not 0: the binary exponent of `x`. -/
def floatIlogbFinite (x : Float) : Int64 :=
  let (f, e) := floatNormalize x
  (floatExpBits f).toInt64 - 1023 + e

/-- `math.Ilogb(x)`: `MinInt32` for 0, `MaxInt32` for NaN and the infinities. -/
def floatIlogb (x : Float) : Int64 :=
  if x == 0.0 then -2147483648
  else if x.isNaN || x.isInf then 2147483647
  else floatIlogbFinite x

/-- `math.Logb(x)`: the binary exponent of `x` as a float; `-Inf` for 0, `+Inf` for
the infinities, `x` for NaN. -/
def floatLogb (x : Float) : Float :=
  if x == 0.0 then -1.0 / 0.0
  else if x.isInf then 1.0 / 0.0
  else if x.isNaN then x
  else (floatIlogbFinite x).toFloat

/-- Go's `modf` for an `f` that is not below 0: the integer part from the bit
pattern, and the rest. -/
def floatModfPos (f : Float) : Float × Float :=
  if f < 1.0 then (if f == 0.0 then (f, f) else (0.0, f)) else
  let e := floatExpBits f - 1023
  let x := if e < 52 then f.toBits &&& ~~~(((1 : UInt64) <<< (52 - e)) - 1) else f.toBits
  (Float.ofBits x, f - Float.ofBits x)

/-- `math.Modf(f)`: a port of Go's `modf`, so the same value as Go, also for `-0`
(`-0`, `-0`), a negative integer (`f`, `-0`), the infinities (`f`, NaN) and NaN. -/
def floatModf (f : Float) : Float × Float :=
  if f < 0.0 then (let r := floatModfPos (-f); (-r.1, -r.2)) else floatModfPos f

/-- `math.Copysign(x, s)`: the magnitude of `x` with the sign bit of `s`, from the
bit patterns as Go computes it (so also for NaN, the infinities and `-0`). -/
def floatCopysign (x s : Float) : Float :=
  Float.ofBits ((x.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (s.toBits &&& 0x8000000000000000))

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

/-- `math.Remainder(x, y)`: the IEEE 754 remainder, `x - n*y` with `n` the integer nearest to
`x/y` (ties to even). A port of Go's `remainder`, with `floatMod`. -/
def floatRemainder (x y : Float) : Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0.0 then 0.0 / 0.0
  else if y.isInf then x
  else
    let sign := x < 0.0
    let x := if x < 0.0 then -x else x
    let y := if y < 0.0 then -y else y
    if x == y then (if sign then -0.0 else 0.0)
    else
      -- HalfMax = MaxFloat64 / 2 and Tiny = 0x0020000000000000.
      let x := if y ≤ Float.ofBits 0x7FDFFFFFFFFFFFFF then floatMod x (y + y) else x
      let x :=
        if y < Float.ofBits 0x0020000000000000 then
          if x + x > y then (let x := x - y; if x + x ≥ y then x - y else x) else x
        else
          let yHalf := 0.5 * y
          if x > yHalf then (let x := x - y; if x ≥ yHalf then x - y else x) else x
      if sign then -x else x

/-- A finite float as a sign, a mantissa and an exponent: the value is `±m * 2^e`. -/
def floatDecode (x : Float) : Bool × Nat × Int :=
  let b := x.toBits
  let e := ((b >>> 52) &&& 0x7FF).toNat
  let f := (b &&& 0xFFFFFFFFFFFFF).toNat
  ((b >>> 63) != 0, if e = 0 then (f, -1074) else (f + 2 ^ 52, (e : Int) - 1075))

/-- The float nearest to `±m * 2^e` (ties to even), with the sign `neg`: `±Inf` past the
largest float, and `±0` below the smallest. -/
def floatRound (neg : Bool) (m : Nat) (e : Int) : Float :=
  let sgn : UInt64 := if neg then 0x8000000000000000 else 0
  if m = 0 then Float.ofBits sgn
  else
    -- The exponent of the last bit that the float keeps.
    let q : Int := max ((Nat.log2 m : Int) + e - 52) (-1074)
    let k := q - e
    let r : Nat :=
      if k ≤ 0 then m * 2 ^ (-k).toNat
      else
        let d := 2 ^ k.toNat
        let t := m / d
        let rem := m % d
        if 2 * rem > d ∨ (2 * rem = d ∧ t % 2 = 1) then t + 1 else t
    let (r, q) := if r = 2 ^ 53 then (2 ^ 52, q + 1) else (r, q)
    if r < 2 ^ 52 then Float.ofBits (sgn ||| UInt64.ofNat r)
    else
      let be := q + 1075
      if be ≥ 2047 then Float.ofBits (sgn ||| 0x7FF0000000000000)
      else Float.ofBits (sgn ||| (UInt64.ofNat be.toNat <<< 52) ||| UInt64.ofNat (r - 2 ^ 52))

/-- `math.FMA(x, y, z)`: `x*y + z` with one rounding. With a zero, an infinity or a NaN among
`x` and `y`, use `x*y + z`. With a zero `z`, round the product once, retaining its sign
even if the result underflows. With an infinite or
NaN `z`, it is `z`. Otherwise the exact sum, rounded once (an exact zero is `+0`), which is
what the FMA instruction that Go uses gives. -/
def floatFMA (x y z : Float) : Float :=
  if x == 0.0 || y == 0.0 || x.isInf || x.isNaN || y.isInf || y.isNaN then x * y + z
  else if z.isInf || z.isNaN then z
  else
    let (sx, mx, ex) := floatDecode x
    let (sy, my, ey) := floatDecode y
    let sp := sx != sy
    if z == 0.0 then floatRound sp (mx * my) (ex + ey)
    else
      let (sz, mz, ez) := floatDecode z
      let ep := ex + ey
      let e0 := min ep ez
      let p : Int := (if sp then -1 else 1) * ((mx * my * 2 ^ (ep - e0).toNat : Nat) : Int)
      let q : Int := (if sz then -1 else 1) * ((mz * 2 ^ (ez - e0).toNat : Nat) : Int)
      let t := p + q
      floatRound (t < 0) t.natAbs e0

/-- Go's tables for `math.Pow10`, as bit patterns: `pow10tab` (1e0 to 1e31), `pow10postab32`
(1e0, 1e32, …, 1e288) and `pow10negtab32` (1e-0, 1e-32, …, 1e-320). -/
def pow10Tab : Array UInt64 := #[
    0x3FF0000000000000, 0x4024000000000000, 0x4059000000000000, 0x408F400000000000,
    0x40C3880000000000, 0x40F86A0000000000, 0x412E848000000000, 0x416312D000000000,
    0x4197D78400000000, 0x41CDCD6500000000, 0x4202A05F20000000, 0x42374876E8000000,
    0x426D1A94A2000000, 0x42A2309CE5400000, 0x42D6BCC41E900000, 0x430C6BF526340000,
    0x4341C37937E08000, 0x4376345785D8A000, 0x43ABC16D674EC800, 0x43E158E460913D00,
    0x4415AF1D78B58C40, 0x444B1AE4D6E2EF50, 0x4480F0CF064DD592, 0x44B52D02C7E14AF6,
    0x44EA784379D99DB4, 0x45208B2A2C280291, 0x4554ADF4B7320335, 0x4589D971E4FE8402,
    0x45C027E72F1F1281, 0x45F431E0FAE6D721, 0x46293E5939A08CEA, 0x465F8DEF8808B024]
def pow10PosTab : Array UInt64 := #[
    0x3FF0000000000000, 0x4693B8B5B5056E17, 0x4D384F03E93FF9F5, 0x53DDF67562D8B363,
    0x5A827748F9301D32, 0x6126C2D4256FFCC3, 0x67CC0E1EF1A724EB, 0x6E714A52DFFC6799,
    0x75154FDD7F73BF3C, 0x7BBA44DF832B8D46]
def pow10NegTab : Array UInt64 := #[
    0x3FF0000000000000, 0x3949F623D5A8A733, 0x32A50FFD44F4A73D, 0x2C0116805EFFAEAA,
    0x255BBA08CF8C979D, 0x1EB67E9C127B6E74, 0x18123FF06EEA847A, 0x116D9CA79D89462A,
    0x0AC8062864AC6F43, 0x04237D99CC506D59, 0x00000000000007E8]

/-- `math.Pow10(n)`: `10^n`, a port of the Go code with its tables (so the same rounding). -/
def floatPow10 (n : Int64) : Float :=
  if 0 ≤ n ∧ n ≤ 308 then
    let k := n.toInt.toNat
    Float.ofBits pow10PosTab[k / 32]! * Float.ofBits pow10Tab[k % 32]!
  else if -323 ≤ n ∧ n ≤ 0 then
    let k := (-n.toInt).toNat
    Float.ofBits pow10NegTab[k / 32]! / Float.ofBits pow10Tab[k % 32]!
  else if n > 0 then 1.0 / 0.0
  else 0.0

/-- Go's `>>` on `uint64`: a shift by 64 or more gives 0 (Lean's `>>>` takes the shift modulo 64). -/
def goShr (v s : UInt64) : UInt64 := if s ≥ 64 then 0 else v >>> s

/-- `math.RoundToEven(x)`: the nearest integer, ties to even. A port of the Go code, with the
bit patterns. -/
def floatRoundToEven (x : Float) : Float :=
  let b := x.toBits
  let e := (b >>> 52) &&& 0x7FF
  if e ≥ 1023 then
    let e := e - 1023
    let b := b + goShr (0x7FFFFFFFFFFFF + (goShr b (52 - e) &&& 1)) e
    Float.ofBits (b &&& ~~~(goShr 0xFFFFFFFFFFFFF e))
  else if e = 1022 ∧ b &&& 0xFFFFFFFFFFFFF ≠ 0 then
    Float.ofBits ((b &&& 0x8000000000000000) ||| 0x3FF0000000000000)
  else Float.ofBits (b &&& 0x8000000000000000)

/-- `math.Nextafter32(x, y)`: the next `float32` after `x` towards `y`. A port of the Go code. -/
def float32Nextafter (x y : Float32) : Float32 :=
  if x.isNaN || y.isNaN then 0.0 / 0.0
  else if x == y then x
  else if x == 0.0 then Float32.ofBits (1 ||| (y.toBits &&& 0x80000000))
  else if (y > x) == (x > 0.0) then Float32.ofBits (x.toBits + 1)
  else Float32.ofBits (x.toBits - 1)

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

/-- Go `math.Trunc(x)`. Status: exact.
[Go 1.24.11, src/math/floor.go:61–74](https://github.com/golang/go/blob/go1.24.11/src/math/floor.go#L61-L74) -/
def mathTrunc (x : Float) : GoM Float := pure (floatTrunc x)

@[spec] theorem mathTrunc_spec (x : Float) : ⦃ True ⦄ mathTrunc x ⦃ fun r => r = floatTrunc x ⦄ := by
  vcgen [mathTrunc]

/-- Go `math.Round(x)`: half away from zero. Status: exact.
[Go 1.24.11, src/math/floor.go:83–112](https://github.com/golang/go/blob/go1.24.11/src/math/floor.go#L83-L112) -/
def mathRound (x : Float) : GoM Float := pure (x.round)

@[spec] theorem mathRound_spec (x : Float) : ⦃ True ⦄ mathRound x ⦃ fun r => r = x.round ⦄ := by
  vcgen [mathRound]

/-- Go `math.Mod(x, y)`. Status: exact.
[Go 1.24.11, src/math/mod.go:22–52](https://github.com/golang/go/blob/go1.24.11/src/math/mod.go#L22-L52) -/
def mathMod (x y : Float) : GoM Float := pure (floatMod x y)

@[spec] theorem mathMod_spec (x y : Float) : ⦃ True ⦄ mathMod x y ⦃ fun r => r = floatMod x y ⦄ := by
  vcgen [mathMod]

/-- Go `math.Max(x, y)`. Status: exact.
[Go 1.24.11, src/math/dim.go:40–64](https://github.com/golang/go/blob/go1.24.11/src/math/dim.go#L40-L64) -/
def mathMax (x y : Float) : GoM Float := pure (floatMax x y)

@[spec] theorem mathMax_spec (x y : Float) : ⦃ True ⦄ mathMax x y ⦃ fun r => r = floatMax x y ⦄ := by
  vcgen [mathMax]

/-- Go `math.Min(x, y)`. Status: exact.
[Go 1.24.11, src/math/dim.go:76–100](https://github.com/golang/go/blob/go1.24.11/src/math/dim.go#L76-L100) -/
def mathMin (x y : Float) : GoM Float := pure (floatMin x y)

@[spec] theorem mathMin_spec (x y : Float) : ⦃ True ⦄ mathMin x y ⦃ fun r => r = floatMin x y ⦄ := by
  vcgen [mathMin]

/-! Lean 4.36 canonicalizes NaNs, so a proof cannot recover their Go
sign and payload from a Float. Each observation needs a fresh input (#337).
The pure entry points remain for older generated code and use tick zero.
Only the GoIO entry points distinguish multiple observations. -/

opaque nanBits64 : Nat → UInt64 := fun a0 =>
  placeholderOn "nanBits64" a0 fun _ => 0x7ff8000000000000
opaque nanBits32 : Nat → UInt32 := fun a0 =>
  placeholderOn "nanBits32" a0 fun _ => 0x7fc00000

/-- [Go Float64bits](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L35).
Exact for non-NaNs, opaque for a NaN. -/
def bits64At (tick : Nat) (x : Float) : UInt64 :=
  if x.isNaN then nanBits64 tick else x.toBits

/-- Go `math.Float64bits`. Status: exact outside NaN, havoc for the NaN sign or bits.
[Go 1.24.11, src/math/unsafe.go:35](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L35) -/
def mathFloat64bits (x : Float) : GoM UInt64 := pure (bits64At 0 x)

@[spec] theorem mathFloat64bits_spec (x : Float) :
    ⦃ True ⦄ mathFloat64bits x ⦃ fun r => x.isNaN = false → r = x.toBits ⦄ := by
  vcgen [mathFloat64bits]
  simp_all [bits64At]

/-- Go `math.Float64bits`. Status: exact outside NaN, havoc for the NaN sign or bits.
[Go 1.24.11, src/math/unsafe.go:35](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L35) -/
def mathFloat64bitsIO (x : Float) : GoIO UInt64 := do
  return bits64At (← World.fresh) x

theorem mathFloat64bitsIO_run (x : Float) (w : World) :
    (mathFloat64bitsIO x).run w = .ok (bits64At w.tick x, { tick := w.tick + 1 }) := rfl

@[spec] theorem mathFloat64bitsIO_spec (x : Float) :
    ⦃ fun _ => True ⦄ mathFloat64bitsIO x ⦃ fun r _ => x.isNaN = false → r = x.toBits ⦄ := by
  vcgen [mathFloat64bitsIO, World.fresh]
  simp_all [bits64At]

/-- Go `math.Float64frombits(b)`. Status: exact.
[Go 1.24.11, src/math/unsafe.go:41](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L41) -/
def mathFloat64frombits (b : UInt64) : GoM Float := pure (Float.ofBits b)

@[spec] theorem mathFloat64frombits_spec (b : UInt64) : ⦃ True ⦄ mathFloat64frombits b ⦃ fun r => r = Float.ofBits b ⦄ := by
  vcgen [mathFloat64frombits]

/-- [Go Float32bits](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L24).
Exact for non-NaNs, opaque for a NaN. -/
def bits32At (tick : Nat) (x : Float32) : UInt32 :=
  if x.isNaN then nanBits32 tick else x.toBits

/-- Go `math.Float32bits`. Status: exact outside NaN, havoc for the NaN sign or bits.
[Go 1.24.11, src/math/unsafe.go:24](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L24) -/
def mathFloat32bits (x : Float32) : GoM UInt32 := pure (bits32At 0 x)

@[spec] theorem mathFloat32bits_spec (x : Float32) :
    ⦃ True ⦄ mathFloat32bits x ⦃ fun r => x.isNaN = false → r = x.toBits ⦄ := by
  vcgen [mathFloat32bits]
  simp_all [bits32At]

/-- Go `math.Float32bits`. Status: exact outside NaN, havoc for the NaN sign or bits.
[Go 1.24.11, src/math/unsafe.go:24](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L24) -/
def mathFloat32bitsIO (x : Float32) : GoIO UInt32 := do
  return bits32At (← World.fresh) x

theorem mathFloat32bitsIO_run (x : Float32) (w : World) :
    (mathFloat32bitsIO x).run w = .ok (bits32At w.tick x, { tick := w.tick + 1 }) := rfl

@[spec] theorem mathFloat32bitsIO_spec (x : Float32) :
    ⦃ fun _ => True ⦄ mathFloat32bitsIO x ⦃ fun r _ => x.isNaN = false → r = x.toBits ⦄ := by
  vcgen [mathFloat32bitsIO, World.fresh]
  simp_all [bits32At]

/-- Go `math.Float32frombits(b)`. Status: exact.
[Go 1.24.11, src/math/unsafe.go:30](https://github.com/golang/go/blob/go1.24.11/src/math/unsafe.go#L30) -/
def mathFloat32frombits (b : UInt32) : GoM Float32 := pure (Float32.ofBits b)

@[spec] theorem mathFloat32frombits_spec (b : UInt32) : ⦃ True ⦄ mathFloat32frombits b ⦃ fun r => r = Float32.ofBits b ⦄ := by
  vcgen [mathFloat32frombits]

/-- Go `math.Pow(x, y)`. Status: havoc.
[Go 1.24.11, src/math/pow.go:48–166](https://github.com/golang/go/blob/go1.24.11/src/math/pow.go#L48-L166) -/
def mathPow (x y : Float) : GoM Float := pure (powValue x y)

@[spec] theorem mathPow_spec (x y : Float) : ⦃ True ⦄ mathPow x y ⦃ fun r => r = powValue x y ⦄ := by
  vcgen [mathPow]

/-- Go `math.Exp(x)`. Status: havoc.
[Go 1.24.11, src/math/exp.go:16–21](https://github.com/golang/go/blob/go1.24.11/src/math/exp.go#L16-L21) -/
def mathExp (x : Float) : GoM Float := pure (expValue x)

@[spec] theorem mathExp_spec (x : Float) : ⦃ True ⦄ mathExp x ⦃ fun r => r = expValue x ⦄ := by
  vcgen [mathExp]

/-- Go `math.Log(x)`. Status: havoc.
[Go 1.24.11, src/math/log.go:81–129](https://github.com/golang/go/blob/go1.24.11/src/math/log.go#L81-L129) -/
def mathLog (x : Float) : GoM Float := pure (logValue x)

@[spec] theorem mathLog_spec (x : Float) : ⦃ True ⦄ mathLog x ⦃ fun r => r = logValue x ⦄ := by
  vcgen [mathLog]

/-- Go `math.Log2(x)`. Status: havoc.
[Go 1.24.11, src/math/log10.go:22–37](https://github.com/golang/go/blob/go1.24.11/src/math/log10.go#L22-L37) -/
def mathLog2 (x : Float) : GoM Float := pure (log2Value x)

@[spec] theorem mathLog2_spec (x : Float) : ⦃ True ⦄ mathLog2 x ⦃ fun r => r = log2Value x ⦄ := by
  vcgen [mathLog2]

/-- Go `math.Sin(x)`. Status: havoc.
[Go 1.24.11, src/math/sin.go:185–244](https://github.com/golang/go/blob/go1.24.11/src/math/sin.go#L185-L244) -/
def mathSin (x : Float) : GoM Float := pure (sinValue x)

@[spec] theorem mathSin_spec (x : Float) : ⦃ True ⦄ mathSin x ⦃ fun r => r = sinValue x ⦄ := by
  vcgen [mathSin]

/-- Go `math.Cos(x)`. Status: havoc.
[Go 1.24.11, src/math/sin.go:118–176](https://github.com/golang/go/blob/go1.24.11/src/math/sin.go#L118-L176) -/
def mathCos (x : Float) : GoM Float := pure (cosValue x)

@[spec] theorem mathCos_spec (x : Float) : ⦃ True ⦄ mathCos x ⦃ fun r => r = cosValue x ⦄ := by
  vcgen [mathCos]

/-- Go `math.Cbrt(x)`. Status: havoc.
[Go 1.24.11, src/math/cbrt.go:26–85](https://github.com/golang/go/blob/go1.24.11/src/math/cbrt.go#L26-L85) -/
def mathCbrt (x : Float) : GoM Float := pure (cbrtValue x)

@[spec] theorem mathCbrt_spec (x : Float) : ⦃ True ⦄ mathCbrt x ⦃ fun r => r = cbrtValue x ⦄ := by
  vcgen [mathCbrt]

/-- Go `math.Hypot(x, y)`. Status: havoc.
[Go 1.24.11, src/math/hypot.go:20–44](https://github.com/golang/go/blob/go1.24.11/src/math/hypot.go#L20-L44) -/
def mathHypot (x y : Float) : GoM Float := pure (hypotValue x y)

@[spec] theorem mathHypot_spec (x y : Float) : ⦃ True ⦄ mathHypot x y ⦃ fun r => r = hypotValue x y ⦄ := by
  vcgen [mathHypot]

/-- Go `math.Log10(x)`. Status: havoc.
[Go 1.24.11, src/math/log10.go:9–18](https://github.com/golang/go/blob/go1.24.11/src/math/log10.go#L9-L18) -/
def mathLog10 (x : Float) : GoM Float := pure (log10Value x)

@[spec] theorem mathLog10_spec (x : Float) : ⦃ True ⦄ mathLog10 x ⦃ fun r => r = log10Value x ⦄ := by
  vcgen [mathLog10]

/-- Go `math.Tan(x)`. Status: havoc.
[Go 1.24.11, src/math/tan.go:83–140](https://github.com/golang/go/blob/go1.24.11/src/math/tan.go#L83-L140) -/
def mathTan (x : Float) : GoM Float := pure (tanValue x)

@[spec] theorem mathTan_spec (x : Float) : ⦃ True ⦄ mathTan x ⦃ fun r => r = tanValue x ⦄ := by
  vcgen [mathTan]

/-- Go `math.Asin(x)`. Status: havoc.
[Go 1.24.11, src/math/asin.go:20–51](https://github.com/golang/go/blob/go1.24.11/src/math/asin.go#L20-L51) -/
def mathAsin (x : Float) : GoM Float := pure (asinValue x)

@[spec] theorem mathAsin_spec (x : Float) : ⦃ True ⦄ mathAsin x ⦃ fun r => r = asinValue x ⦄ := by
  vcgen [mathAsin]

/-- Go `math.Acos(x)`. Status: havoc.
[Go 1.24.11, src/math/asin.go:58–67](https://github.com/golang/go/blob/go1.24.11/src/math/asin.go#L58-L67) -/
def mathAcos (x : Float) : GoM Float := pure (acosValue x)

@[spec] theorem mathAcos_spec (x : Float) : ⦃ True ⦄ mathAcos x ⦃ fun r => r = acosValue x ⦄ := by
  vcgen [mathAcos]

/-- Go `math.Atan(x)`. Status: havoc.
[Go 1.24.11, src/math/atan.go:96–111](https://github.com/golang/go/blob/go1.24.11/src/math/atan.go#L96-L111) -/
def mathAtan (x : Float) : GoM Float := pure (atanValue x)

@[spec] theorem mathAtan_spec (x : Float) : ⦃ True ⦄ mathAtan x ⦃ fun r => r = atanValue x ⦄ := by
  vcgen [mathAtan]

/-- Go `math.Sinh(x)`. Status: havoc.
[Go 1.24.11, src/math/sinh.go:26–70](https://github.com/golang/go/blob/go1.24.11/src/math/sinh.go#L26-L70) -/
def mathSinh (x : Float) : GoM Float := pure (sinhValue x)

@[spec] theorem mathSinh_spec (x : Float) : ⦃ True ⦄ mathSinh x ⦃ fun r => r = sinhValue x ⦄ := by
  vcgen [mathSinh]

/-- Go `math.Cosh(x)`. Status: havoc.
[Go 1.24.11, src/math/sinh.go:79–93](https://github.com/golang/go/blob/go1.24.11/src/math/sinh.go#L79-L93) -/
def mathCosh (x : Float) : GoM Float := pure (coshValue x)

@[spec] theorem mathCosh_spec (x : Float) : ⦃ True ⦄ mathCosh x ⦃ fun r => r = coshValue x ⦄ := by
  vcgen [mathCosh]

/-- Go `math.Tanh(x)`. Status: havoc.
[Go 1.24.11, src/math/tanh.go:75–105](https://github.com/golang/go/blob/go1.24.11/src/math/tanh.go#L75-L105) -/
def mathTanh (x : Float) : GoM Float := pure (tanhValue x)

@[spec] theorem mathTanh_spec (x : Float) : ⦃ True ⦄ mathTanh x ⦃ fun r => r = tanhValue x ⦄ := by
  vcgen [mathTanh]

/-- Go `math.Exp2(x)`. Status: havoc.
[Go 1.24.11, src/math/exp.go:142–185](https://github.com/golang/go/blob/go1.24.11/src/math/exp.go#L142-L185) -/
def mathExp2 (x : Float) : GoM Float := pure (exp2Value x)

@[spec] theorem mathExp2_spec (x : Float) : ⦃ True ⦄ mathExp2 x ⦃ fun r => r = exp2Value x ⦄ := by
  vcgen [mathExp2]

/-- Go `math.Expm1(x)`. Status: havoc.
[Go 1.24.11, src/math/expm1.go:126–244](https://github.com/golang/go/blob/go1.24.11/src/math/expm1.go#L126-L244) -/
def mathExpm1 (x : Float) : GoM Float := pure (expm1Value x)

@[spec] theorem mathExpm1_spec (x : Float) : ⦃ True ⦄ mathExpm1 x ⦃ fun r => r = expm1Value x ⦄ := by
  vcgen [mathExpm1]

/-- Go `math.Log1p(x)`. Status: havoc.
[Go 1.24.11, src/math/log1p.go:96–203](https://github.com/golang/go/blob/go1.24.11/src/math/log1p.go#L96-L203) -/
def mathLog1p (x : Float) : GoM Float := pure (log1pValue x)

@[spec] theorem mathLog1p_spec (x : Float) : ⦃ True ⦄ mathLog1p x ⦃ fun r => r = log1pValue x ⦄ := by
  vcgen [mathLog1p]

/-- Go `math.Atan2(y, x)`. Status: havoc.
[Go 1.24.11, src/math/atan2.go:30–77](https://github.com/golang/go/blob/go1.24.11/src/math/atan2.go#L30-L77) -/
def mathAtan2 (y x : Float) : GoM Float := pure (atan2Value y x)

@[spec] theorem mathAtan2_spec (y x : Float) : ⦃ True ⦄ mathAtan2 y x ⦃ fun r => r = atan2Value y x ⦄ := by
  vcgen [mathAtan2]

/-- Go `math.Frexp(f)`. Status: exact.
[Go 1.24.11, src/math/frexp.go:17–39](https://github.com/golang/go/blob/go1.24.11/src/math/frexp.go#L17-L39) -/
def mathFrexp (f : Float) : GoM (Float × Int64) := pure (floatFrexp f)

@[spec] theorem mathFrexp_spec (f : Float) : ⦃ True ⦄ mathFrexp f ⦃ fun r => r = floatFrexp f ⦄ := by
  vcgen [mathFrexp]

/-- Go `math.Ldexp(frac, exp)`. Status: exact.
[Go 1.24.11, src/math/ldexp.go:15–51](https://github.com/golang/go/blob/go1.24.11/src/math/ldexp.go#L15-L51) -/
def mathLdexp (frac : Float) (exp : Int64) : GoM Float := pure (floatLdexp frac exp)

@[spec] theorem mathLdexp_spec (frac : Float) (exp : Int64) : ⦃ True ⦄ mathLdexp frac exp ⦃ fun r => r = floatLdexp frac exp ⦄ := by
  vcgen [mathLdexp]

/-- Go `math.Modf(f)`. Status: exact.
[Go 1.24.11, src/math/modf.go:14–43](https://github.com/golang/go/blob/go1.24.11/src/math/modf.go#L14-L43) -/
def mathModf (f : Float) : GoM (Float × Float) := pure (floatModf f)

@[spec] theorem mathModf_spec (f : Float) : ⦃ True ⦄ mathModf f ⦃ fun r => r = floatModf f ⦄ := by
  vcgen [mathModf]

/-- Go `math.Erf(x)`. Status: havoc.
[Go 1.24.11, src/math/erf.go:189–265](https://github.com/golang/go/blob/go1.24.11/src/math/erf.go#L189-L265) -/
def mathErf (x : Float) : GoM Float := pure (erfValue x)

@[spec] theorem mathErf_spec (x : Float) : ⦃ True ⦄ mathErf x ⦃ fun r => r = erfValue x ⦄ := by
  vcgen [mathErf]

/-- Go `math.Erfc(x)`. Status: havoc.
[Go 1.24.11, src/math/erf.go:274–351](https://github.com/golang/go/blob/go1.24.11/src/math/erf.go#L274-L351) -/
def mathErfc (x : Float) : GoM Float := pure (erfcValue x)

@[spec] theorem mathErfc_spec (x : Float) : ⦃ True ⦄ mathErfc x ⦃ fun r => r = erfcValue x ⦄ := by
  vcgen [mathErfc]

/-- Go `math.Gamma(x)`. Status: havoc.
[Go 1.24.11, src/math/gamma.go:131–214](https://github.com/golang/go/blob/go1.24.11/src/math/gamma.go#L131-L214) -/
def mathGamma (x : Float) : GoM Float := pure (gammaValue x)

@[spec] theorem mathGamma_spec (x : Float) : ⦃ True ⦄ mathGamma x ⦃ fun r => r = gammaValue x ⦄ := by
  vcgen [mathGamma]

/-- Go `math.Logb(x)`. Status: exact.
[Go 1.24.11, src/math/logb.go:14–25](https://github.com/golang/go/blob/go1.24.11/src/math/logb.go#L14-L25) -/
def mathLogb (x : Float) : GoM Float := pure (floatLogb x)

@[spec] theorem mathLogb_spec (x : Float) : ⦃ True ⦄ mathLogb x ⦃ fun r => r = floatLogb x ⦄ := by
  vcgen [mathLogb]

/-- Go `math.Nextafter(x, y)`. Status: exact.
[Go 1.24.11, src/math/nextafter.go:37–51](https://github.com/golang/go/blob/go1.24.11/src/math/nextafter.go#L37-L51) -/
def mathNextafter (x y : Float) : GoM Float := pure (floatNextafter x y)

@[spec] theorem mathNextafter_spec (x y : Float) : ⦃ True ⦄ mathNextafter x y ⦃ fun r => r = floatNextafter x y ⦄ := by
  vcgen [mathNextafter]

/-- Go `math.Dim(x, y)`. Status: exact.
[Go 1.24.11, src/math/dim.go:14–27](https://github.com/golang/go/blob/go1.24.11/src/math/dim.go#L14-L27) -/
def mathDim (x y : Float) : GoM Float := pure (floatDim x y)

@[spec] theorem mathDim_spec (x y : Float) : ⦃ True ⦄ mathDim x y ⦃ fun r => r = floatDim x y ⦄ := by
  vcgen [mathDim]

/-- Go `math.Pow10(n)`. Status: exact.
[Go 1.24.11, src/math/pow10.go:7–47](https://github.com/golang/go/blob/go1.24.11/src/math/pow10.go#L7-L47) -/
def mathPow10 (n : Int64) : GoM Float := pure (floatPow10 n)

@[spec] theorem mathPow10_spec (n : Int64) : ⦃ True ⦄ mathPow10 n ⦃ fun r => r = floatPow10 n ⦄ := by
  vcgen [mathPow10]

/-- Go `math.RoundToEven(x)`. Status: exact.
[Go 1.24.11, src/math/floor.go:121–151](https://github.com/golang/go/blob/go1.24.11/src/math/floor.go#L121-L151) -/
def mathRoundToEven (x : Float) : GoM Float := pure (floatRoundToEven x)

@[spec] theorem mathRoundToEven_spec (x : Float) : ⦃ True ⦄ mathRoundToEven x ⦃ fun r => r = floatRoundToEven x ⦄ := by
  vcgen [mathRoundToEven]

/-- Go `math.Nextafter32(x, y)`. Status: exact.
[Go 1.24.11, src/math/nextafter.go:14–28](https://github.com/golang/go/blob/go1.24.11/src/math/nextafter.go#L14-L28) -/
def mathNextafter32 (x y : Float32) : GoM Float32 := pure (float32Nextafter x y)

@[spec] theorem mathNextafter32_spec (x y : Float32) : ⦃ True ⦄ mathNextafter32 x y ⦃ fun r => r = float32Nextafter x y ⦄ := by
  vcgen [mathNextafter32]

/-- Go `math.Asinh(x)`. Status: havoc.
[Go 1.24.11, src/math/asinh.go:40–77](https://github.com/golang/go/blob/go1.24.11/src/math/asinh.go#L40-L77) -/
def mathAsinh (x : Float) : GoM Float := pure (asinhValue x)

@[spec] theorem mathAsinh_spec (x : Float) : ⦃ True ⦄ mathAsinh x ⦃ fun r => r = asinhValue x ⦄ := by
  vcgen [mathAsinh]

/-- Go `math.Acosh(x)`. Status: havoc.
[Go 1.24.11, src/math/acosh.go:43–65](https://github.com/golang/go/blob/go1.24.11/src/math/acosh.go#L43-L65) -/
def mathAcosh (x : Float) : GoM Float := pure (acoshValue x)

@[spec] theorem mathAcosh_spec (x : Float) : ⦃ True ⦄ mathAcosh x ⦃ fun r => r = acoshValue x ⦄ := by
  vcgen [mathAcosh]

/-- Go `math.Atanh(x)`. Status: havoc.
[Go 1.24.11, src/math/atanh.go:48–85](https://github.com/golang/go/blob/go1.24.11/src/math/atanh.go#L48-L85) -/
def mathAtanh (x : Float) : GoM Float := pure (atanhValue x)

@[spec] theorem mathAtanh_spec (x : Float) : ⦃ True ⦄ mathAtanh x ⦃ fun r => r = atanhValue x ⦄ := by
  vcgen [mathAtanh]

/-- Go `math.Erfinv(x)`. Status: havoc.
[Go 1.24.11, src/math/erfinv.go:77–117](https://github.com/golang/go/blob/go1.24.11/src/math/erfinv.go#L77-L117) -/
def mathErfinv (x : Float) : GoM Float := pure (erfinvValue x)

@[spec] theorem mathErfinv_spec (x : Float) : ⦃ True ⦄ mathErfinv x ⦃ fun r => r = erfinvValue x ⦄ := by
  vcgen [mathErfinv]

/-- Go `math.Erfcinv(x)`. Status: havoc.
[Go 1.24.11, src/math/erfinv.go:127–129](https://github.com/golang/go/blob/go1.24.11/src/math/erfinv.go#L127-L129) -/
def mathErfcinv (x : Float) : GoM Float := pure (erfcinvValue x)

@[spec] theorem mathErfcinv_spec (x : Float) : ⦃ True ⦄ mathErfcinv x ⦃ fun r => r = erfcinvValue x ⦄ := by
  vcgen [mathErfcinv]

/-- Go `math.J0(x)`. Status: havoc.
[Go 1.24.11, src/math/j0.go:77–146](https://github.com/golang/go/blob/go1.24.11/src/math/j0.go#L77-L146) -/
def mathJ0 (x : Float) : GoM Float := pure (j0Value x)

@[spec] theorem mathJ0_spec (x : Float) : ⦃ True ⦄ mathJ0 x ⦃ fun r => r = j0Value x ⦄ := by
  vcgen [mathJ0]

/-- Go `math.J1(x)`. Status: havoc.
[Go 1.24.11, src/math/j1.go:75–146](https://github.com/golang/go/blob/go1.24.11/src/math/j1.go#L75-L146) -/
def mathJ1 (x : Float) : GoM Float := pure (j1Value x)

@[spec] theorem mathJ1_spec (x : Float) : ⦃ True ⦄ mathJ1 x ⦃ fun r => r = j1Value x ⦄ := by
  vcgen [mathJ1]

/-- Go `math.Y0(x)`. Status: havoc.
[Go 1.24.11, src/math/j0.go:156–228](https://github.com/golang/go/blob/go1.24.11/src/math/j0.go#L156-L228) -/
def mathY0 (x : Float) : GoM Float := pure (y0Value x)

@[spec] theorem mathY0_spec (x : Float) : ⦃ True ⦄ mathY0 x ⦃ fun r => r = y0Value x ⦄ := by
  vcgen [mathY0]

/-- Go `math.Y1(x)`. Status: havoc.
[Go 1.24.11, src/math/j1.go:156–223](https://github.com/golang/go/blob/go1.24.11/src/math/j1.go#L156-L223) -/
def mathY1 (x : Float) : GoM Float := pure (y1Value x)

@[spec] theorem mathY1_spec (x : Float) : ⦃ True ⦄ mathY1 x ⦃ fun r => r = y1Value x ⦄ := by
  vcgen [mathY1]

/-- Go `math.Jn(n, x)`. Status: havoc.
[Go 1.24.11, src/math/jn.go:54–224](https://github.com/golang/go/blob/go1.24.11/src/math/jn.go#L54-L224) -/
def mathJn (n : Int64) (x : Float) : GoM Float := pure (jnValue n x)

@[spec] theorem mathJn_spec (n : Int64) (x : Float) : ⦃ True ⦄ mathJn n x ⦃ fun r => r = jnValue n x ⦄ := by
  vcgen [mathJn]

/-- Go `math.Yn(n, x)`. Status: havoc.
[Go 1.24.11, src/math/jn.go:235–306](https://github.com/golang/go/blob/go1.24.11/src/math/jn.go#L235-L306) -/
def mathYn (n : Int64) (x : Float) : GoM Float := pure (ynValue n x)

@[spec] theorem mathYn_spec (n : Int64) (x : Float) : ⦃ True ⦄ mathYn n x ⦃ fun r => r = ynValue n x ⦄ := by
  vcgen [mathYn]

/-- Go `math.Sincos(x)`. Status: havoc.
[Go 1.24.11, src/math/sincos.go:16–73](https://github.com/golang/go/blob/go1.24.11/src/math/sincos.go#L16-L73) -/
def mathSincos (x : Float) : GoM (Float × Float) := pure (sincosValue x)

@[spec] theorem mathSincos_spec (x : Float) : ⦃ True ⦄ mathSincos x ⦃ fun r => r = sincosValue x ⦄ := by
  vcgen [mathSincos]

/-- Go `math.Lgamma(x)`. Status: havoc.
[Go 1.24.11, src/math/lgamma.go:175–322](https://github.com/golang/go/blob/go1.24.11/src/math/lgamma.go#L175-L322) -/
def mathLgamma (x : Float) : GoM (Float × Int64) := pure (lgammaValue x)

@[spec] theorem mathLgamma_spec (x : Float) : ⦃ True ⦄ mathLgamma x ⦃ fun r => r = lgammaValue x ⦄ := by
  vcgen [mathLgamma]

/-- Go `math.Remainder(x, y)`. Status: exact.
[Go 1.24.11, src/math/remainder.go:38–95](https://github.com/golang/go/blob/go1.24.11/src/math/remainder.go#L38-L95) -/
def mathRemainder (x y : Float) : GoM Float := pure (floatRemainder x y)

@[spec] theorem mathRemainder_spec (x y : Float) : ⦃ True ⦄ mathRemainder x y ⦃ fun r => r = floatRemainder x y ⦄ := by
  vcgen [mathRemainder]

/-- Go `math.FMA(x, y, z)`. Status: exact for hardware FMA (see docs/trust.md for the software fallback).
[Go 1.24.11, src/math/fma.go:95–175](https://github.com/golang/go/blob/go1.24.11/src/math/fma.go#L95-L175) -/
def mathFMA (x y z : Float) : GoM Float := pure (floatFMA x y z)

@[spec] theorem mathFMA_spec (x y z : Float) : ⦃ True ⦄ mathFMA x y z ⦃ fun r => r = floatFMA x y z ⦄ := by
  vcgen [mathFMA]

/-- Go `math.Ilogb(x)`. Status: exact.
[Go 1.24.11, src/math/logb.go:34–45](https://github.com/golang/go/blob/go1.24.11/src/math/logb.go#L34-L45) -/
def mathIlogb (x : Float) : GoM Int64 := pure (floatIlogb x)

@[spec] theorem mathIlogb_spec (x : Float) : ⦃ True ⦄ mathIlogb x ⦃ fun r => r = floatIlogb x ⦄ := by
  vcgen [mathIlogb]

/-- Go `math.Signbit(x)`. Status: exact outside NaN, havoc for the NaN sign or bits.
[Go 1.24.11, src/math/signbit.go:8–10](https://github.com/golang/go/blob/go1.24.11/src/math/signbit.go#L8-L10) -/
def mathSignbit (x : Float) : GoM Bool := pure ((bits64At 0 x >>> 63) != 0)

@[spec] theorem mathSignbit_spec (x : Float) :
    ⦃ True ⦄ mathSignbit x ⦃ fun r => x.isNaN = false → r = floatSignbit x ⦄ := by
  vcgen [mathSignbit]
  simp_all [floatSignbit, bits64At]

/-- Go `math.Signbit`. Status: exact outside NaN, havoc for the NaN sign or bits.
[Go 1.24.11, src/math/signbit.go:8–10](https://github.com/golang/go/blob/go1.24.11/src/math/signbit.go#L8-L10) -/
def mathSignbitIO (x : Float) : GoIO Bool := do
  return (bits64At (← World.fresh) x >>> 63) != 0

theorem mathSignbitIO_run (x : Float) (w : World) :
    (mathSignbitIO x).run w = .ok ((bits64At w.tick x >>> 63) != 0, { tick := w.tick + 1 }) := rfl

@[spec] theorem mathSignbitIO_spec (x : Float) :
    ⦃ fun _ => True ⦄ mathSignbitIO x ⦃ fun r _ => x.isNaN = false → r = floatSignbit x ⦄ := by
  vcgen [mathSignbitIO, World.fresh]
  simp_all [floatSignbit, bits64At]

/-- Go Copysign observes the sign even when s is NaN. -/
def copySignAt (tick : Nat) (x s : Float) : Float :=
  Float.ofBits ((x.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (bits64At tick s &&& 0x8000000000000000))

/-- Go `math.Copysign`. Status: exact for a non-NaN sign source, havoc for a NaN sign source.
[Go 1.24.11, src/math/copysign.go:9–12](https://github.com/golang/go/blob/go1.24.11/src/math/copysign.go#L9-L12) -/
def mathCopysign (x s : Float) : GoM Float := pure (copySignAt 0 x s)

@[spec] theorem mathCopysign_spec (x s : Float) :
    ⦃ True ⦄ mathCopysign x s ⦃ fun r => s.isNaN = false → r = floatCopysign x s ⦄ := by
  vcgen [mathCopysign]
  simp_all [copySignAt, floatCopysign, bits64At]

/-- Go `math.Copysign`. Status: exact for a non-NaN sign source, havoc for a NaN sign source.
[Go 1.24.11, src/math/copysign.go:9–12](https://github.com/golang/go/blob/go1.24.11/src/math/copysign.go#L9-L12) -/
def mathCopysignIO (x s : Float) : GoIO Float := do
  return copySignAt (← World.fresh) x s

theorem mathCopysignIO_run (x s : Float) (w : World) :
    (mathCopysignIO x s).run w = .ok (copySignAt w.tick x s, { tick := w.tick + 1 }) := rfl

@[spec] theorem mathCopysignIO_spec (x s : Float) :
    ⦃ fun _ => True ⦄ mathCopysignIO x s ⦃ fun r _ => s.isNaN = false → r = floatCopysign x s ⦄ := by
  vcgen [mathCopysignIO, World.fresh]
  simp_all [copySignAt, floatCopysign, bits64At]

/-- Go `math.Abs(x)`. Status: exact.
[Go 1.24.11, src/math/abs.go:13–15](https://github.com/golang/go/blob/go1.24.11/src/math/abs.go#L13-L15) -/
def mathAbs (x : Float) : GoM Float := pure x.abs

@[spec] theorem mathAbs_spec (x : Float) : ⦃ True ⦄ mathAbs x ⦃ fun r => r = x.abs ⦄ := by
  vcgen [mathAbs]

/-- Go `math.Floor(x)`. Status: exact.
[Go 1.24.11, src/math/floor.go:14–34](https://github.com/golang/go/blob/go1.24.11/src/math/floor.go#L14-L34) -/
def mathFloor (x : Float) : GoM Float := pure x.floor

@[spec] theorem mathFloor_spec (x : Float) : ⦃ True ⦄ mathFloor x ⦃ fun r => r = x.floor ⦄ := by
  vcgen [mathFloor]

/-- Go `math.Ceil(x)`. Status: exact.
[Go 1.24.11, src/math/floor.go:43–52](https://github.com/golang/go/blob/go1.24.11/src/math/floor.go#L43-L52) -/
def mathCeil (x : Float) : GoM Float := pure x.ceil

@[spec] theorem mathCeil_spec (x : Float) : ⦃ True ⦄ mathCeil x ⦃ fun r => r = x.ceil ⦄ := by
  vcgen [mathCeil]

/-- Go `math.Sqrt(x)`. Status: exact.
[Go 1.24.11, src/math/sqrt.go:93–95](https://github.com/golang/go/blob/go1.24.11/src/math/sqrt.go#L93-L95) -/
def mathSqrt (x : Float) : GoM Float := pure x.sqrt

@[spec] theorem mathSqrt_spec (x : Float) : ⦃ True ⦄ mathSqrt x ⦃ fun r => r = x.sqrt ⦄ := by
  vcgen [mathSqrt]

/-- Go `math.IsNaN(x)`. Status: exact.
[Go 1.24.11, src/math/bits.go:34–40](https://github.com/golang/go/blob/go1.24.11/src/math/bits.go#L34-L40) -/
def mathIsNaN (x : Float) : GoM Bool := pure x.isNaN

@[spec] theorem mathIsNaN_spec (x : Float) : ⦃ True ⦄ mathIsNaN x ⦃ fun r => r = x.isNaN ⦄ := by
  vcgen [mathIsNaN]

/-- Go `math.IsInf(x, sign)`: `+Inf` if `sign > 0`, `-Inf` if `sign < 0`, either if `sign = 0`. Status: exact.
[Go 1.24.11, src/math/bits.go:46–52](https://github.com/golang/go/blob/go1.24.11/src/math/bits.go#L46-L52) -/
def mathIsInf (x : Float) (sign : Int64) : GoM Bool :=
  pure (if sign > 0 then x == (1.0 / 0.0) else if sign < 0 then x == (-1.0 / 0.0) else x.isInf)

@[spec] theorem mathIsInf_spec (x : Float) (sign : Int64) :
    ⦃ True ⦄ mathIsInf x sign
    ⦃ fun r => r = (if sign > 0 then x == (1.0 / 0.0) else if sign < 0 then x == (-1.0 / 0.0) else x.isInf) ⦄ := by
  vcgen [mathIsInf]

/-- Go `math.Inf(sign)`: `+Inf` if `sign >= 0`, else `-Inf`. Status: exact.
[Go 1.24.11, src/math/bits.go:20–28](https://github.com/golang/go/blob/go1.24.11/src/math/bits.go#L20-L28) -/
def mathInf (sign : Int64) : GoM Float := pure (if sign >= 0 then 1.0 / 0.0 else -1.0 / 0.0)

@[spec] theorem mathInf_spec (sign : Int64) :
    ⦃ True ⦄ mathInf sign ⦃ fun r => r = (if sign >= 0 then 1.0 / 0.0 else -1.0 / 0.0) ⦄ := by
  vcgen [mathInf]

/-- Go `math.NaN()`. Status: exact.
[Go 1.24.11, src/math/bits.go:31](https://github.com/golang/go/blob/go1.24.11/src/math/bits.go#L31) -/
def mathNaN : GoM Float := pure (0.0 / 0.0)

@[spec] theorem mathNaN_spec : ⦃ True ⦄ mathNaN ⦃ fun r => r = 0.0 / 0.0 ⦄ := by
  vcgen [mathNaN]

/-- Status: havoc. When the padded output exceeds all allocation limits
we cannot promise even a normal return or a recoverable panic. -/
opaque extremeFormatFloat : Float → UInt8 → Int64 → Int64 → GoM GoString :=
  fun a0 a1 a2 a3 => placeholderOn "extremeFormatFloat" (a0, a1, a2, a3) fun _ => .ok unknownText

/-- At the four largest precisions the signed addition `prec+4` wraps.
The initial capacity then falls back to 24. Some formats can still
succeed: e.g. `g` elides trailing zeros, and nonfinite inputs need no
padding. In the padded formats a finite value would require more bytes
than the runtime permits. Leave that entire outcome opaque. At MaxInt the
requested digit count for `e` or `E` wraps first, causing a Ryu panic.
[Go 1.24.11, src/strconv/ftoa.go:135–234](https://github.com/golang/go/blob/go1.24.11/src/strconv/ftoa.go#L135-L234)
[Go 1.24.11, src/strconv/ftoaryu.go:20–121](https://github.com/golang/go/blob/go1.24.11/src/strconv/ftoaryu.go#L20-L121)
[Go 1.24.11, src/strconv/ftoaryu.go:522–530](https://github.com/golang/go/blob/go1.24.11/src/strconv/ftoaryu.go#L522-L530) -/
def formatFloatWrapped (f : Float) (fmt : UInt8) (prec bitSize : Int64) : GoM GoString :=
  let x := if bitSize == 32 then f.toFloat32.toFloat else f
  let scientific := fmt == 101 || fmt == 69 -- e, E
  if x.isNaN || x.isInf then pure (formatFloatText f fmt prec bitSize)
  else if scientific && prec == Int64.maxValue && bitSize == 32 then
    throw (.panic "ryuFtoaFixed32 called with negative prec")
  else if scientific && prec == Int64.maxValue && x != 0.0 then
    throw (.panic "mult128bitPow10: power of 10 is out of range")
  else if scientific || fmt == 102 || fmt == 120 || fmt == 88 then -- f, x, X
    extremeFormatFloat f fmt prec bitSize
  else pure (formatFloatText f fmt prec bitSize)

/-- Go `strconv.FormatFloat(f, fmt, prec, bitSize)`. Status: havoc for
text and unallocatable padded outputs. Go checks the initial byte
capacity before checking bitSize. On amd64 and non-iOS arm64 Go
1.24.11 has `maxAlloc = 1<<48`. The first test characterizes
`max(prec+4, 24) > maxAlloc` including signed wrap. Ordinary resource
exhaustion is outside the model.
[Go 1.24.11, src/strconv/ftoa.go:49–163](https://github.com/golang/go/blob/go1.24.11/src/strconv/ftoa.go#L49-L163)
[Go 1.24.11, src/runtime/malloc.go:210–217](https://github.com/golang/go/blob/go1.24.11/src/runtime/malloc.go#L210-L217)
[Go 1.24.11, src/runtime/slice.go:101–117](https://github.com/golang/go/blob/go1.24.11/src/runtime/slice.go#L101-L117) -/
def strconvFormatFloat (f : Float) (fmt : UInt8) (prec bitSize : Int64) : GoM GoString :=
  if 2^48 - 4 < prec.toInt ∧ prec.toInt ≤ 2^63 - 5 then throw (.panic "makeslice: cap out of range")
  else if bitSize.toInt ≠ 32 ∧ bitSize.toInt ≠ 64 then throw (.panic "strconv: illegal AppendFloat/FormatFloat bitSize")
  else if 2^63 - 5 < prec.toInt then formatFloatWrapped f fmt prec bitSize
  else pure (formatFloatText f fmt prec bitSize)

theorem strconvFormatFloat_capacity_overflow (f : Float) (fmt : UInt8) (prec bitSize : Int64)
    (h : 2^48 - 4 < prec.toInt ∧ prec.toInt ≤ 2^63 - 5) :
    strconvFormatFloat f fmt prec bitSize = throw (.panic "makeslice: cap out of range") := by
  rw [strconvFormatFloat, ite_eq_left h]

theorem strconvFormatFloat_invalid_size (f : Float) (fmt : UInt8) (prec bitSize : Int64)
    (hp : ¬ (2^48 - 4 < prec.toInt ∧ prec.toInt ≤ 2^63 - 5))
    (hb : bitSize.toInt ≠ 32 ∧ bitSize.toInt ≠ 64) :
    strconvFormatFloat f fmt prec bitSize = throw (.panic "strconv: illegal AppendFloat/FormatFloat bitSize") := by
  rw [strconvFormatFloat, ite_eq_right hp, ite_eq_left hb]

theorem strconvFormatFloat_wrapped (f : Float) (fmt : UInt8) (prec bitSize : Int64)
    (hp : 2^63 - 5 < prec.toInt) (hb : bitSize.toInt = 32 ∨ bitSize.toInt = 64) :
    strconvFormatFloat f fmt prec bitSize = formatFloatWrapped f fmt prec bitSize := by
  rw [strconvFormatFloat, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]

@[spec] theorem strconvFormatFloat_spec (f : Float) (fmt : UInt8) (prec bitSize : Int64) :
    ⦃ (bitSize.toInt = 32 ∨ bitSize.toInt = 64) ∧ prec.toInt ≤ 2^48 - 4 ⦄
    strconvFormatFloat f fmt prec bitSize
    ⦃ fun r => r = formatFloatText f fmt prec bitSize ⦄ := by
  unfold strconvFormatFloat
  split
  · vcgen
    omega
  split
  · vcgen
    omega
  split
  · cases formatFloatWrapped f fmt prec bitSize with
    | ok r =>
      change ⦃ _ ⦄ (pure r : GoM GoString) ⦃ _ ⦄
      vcgen
      omega
    | error e =>
      change ⦃ _ ⦄ (throw e : GoM GoString) ⦃ _ ⦄
      vcgen
      omega
  · vcgen

/-- One to twenty decimal digits form a complete float literal with value
below 10^20. At 64 bits rounding may lose precision but cannot overflow.
Keep the error opaque for other spellings and widths.
[Go 1.24.11, src/strconv/atof.go:617–710](https://github.com/golang/go/blob/go1.24.11/src/strconv/atof.go#L617-L710) -/
def parseFloatResultError (s : GoString) (bitSize : Int64) : Option Err :=
  if bitSize = 64 ∧ s.size ≤ 20 ∧ Strconv.isNumeral 10 s.data.toList then none
  else parseFloatError s bitSize

theorem parseFloatResultError_decimal (s : GoString) (hmin : 1 ≤ s.size) (hmax : s.size ≤ 20)
    (hd : ∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    parseFloatResultError s 64 = none := by
  have hn : s.data.toList ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [Array.length_toList, List.length_nil, GoString.size] at this hmin
    omega
  unfold parseFloatResultError
  apply ite_eq_left
  refine ⟨rfl, hmax, ?_⟩
  simp only [Strconv.isNumeral, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨by rw [List.isEmpty_eq_false_iff.mpr hn]; rfl, ?_⟩
  intro c hc
  have h := hd c hc
  rw [Strconv.digitVal, ite_eq_left h]
  omega

/-- Go `strconv.ParseFloat(s, bitSize)`. Status: havoc for the float value
and for errors outside the bounded unsigned decimal case.
[Go 1.24.11, src/strconv/atof.go:695–701](https://github.com/golang/go/blob/go1.24.11/src/strconv/atof.go#L695-L701) -/
def strconvParseFloat (s : GoString) (bitSize : Int64) : GoM (Float × Option Err) :=
  pure (parseFloatValue s bitSize, parseFloatResultError s bitSize)

@[spec] theorem strconvParseFloat_spec (s : GoString) (bitSize : Int64) :
    ⦃ True ⦄ strconvParseFloat s bitSize
    ⦃ fun (v, e) => v = parseFloatValue s bitSize ∧ e = parseFloatResultError s bitSize ⦄ := by
  vcgen [strconvParseFloat]

theorem strconvParseFloat_decimal (s : GoString) (hmin : 1 ≤ s.size) (hmax : s.size ≤ 20)
    (hd : ∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    strconvParseFloat s 64 = .ok (parseFloatValue s 64, none) := by
  rw [strconvParseFloat, parseFloatResultError_decimal s hmin hmax hd]
  rfl

end Std

end Go2Lean
