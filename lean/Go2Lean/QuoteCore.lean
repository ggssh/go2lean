/-
Go 1.27.4 src/strconv/quote.go
* [appendQuotedWith, appendQuotedRuneWith and appendEscapedRune](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L31-L115)
* [IsPrint and IsGraphic](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L518-L581)

Status: exact for ASCII-only quoting. Other modes assume Unicode 17
printability and graphic tables. Go 1.24 uses Unicode 15.
The error constructors in Strings need these functions before Gen.Unicode
can be imported. TestPrintData derives the same tables from std/unicode.
-/
import Go2Lean.Str
import Go2Lean.PrintData

namespace Go2Lean.GoString

/-- The UTF-8 encoding of the rune `r`, as Go's `utf8.EncodeRune`: a value
that is not a valid rune (negative, more than U+10FFFF, or a surrogate half)
gives U+FFFD. -/
def encodeRune (r : Int32) : List UInt8 :=
  if r.toInt < 0 ∨ 0x10FFFF < r.toInt ∨ (0xD800 ≤ r.toInt ∧ r.toInt ≤ 0xDFFF) then [0xEF, 0xBF, 0xBD]
  else if r.toInt.toNat < 0x80 then [UInt8.ofNat r.toInt.toNat]
  else if r.toInt.toNat < 0x800 then
    [UInt8.ofNat (0xC0 + r.toInt.toNat / 64), UInt8.ofNat (0x80 + r.toInt.toNat % 64)]
  else if r.toInt.toNat < 0x10000 then
    [UInt8.ofNat (0xE0 + r.toInt.toNat / 4096), UInt8.ofNat (0x80 + r.toInt.toNat / 64 % 64),
     UInt8.ofNat (0x80 + r.toInt.toNat % 64)]
  else
    [UInt8.ofNat (0xF0 + r.toInt.toNat / 262144), UInt8.ofNat (0x80 + r.toInt.toNat / 4096 % 64),
     UInt8.ofNat (0x80 + r.toInt.toNat / 64 % 64), UInt8.ofNat (0x80 + r.toInt.toNat % 64)]

theorem length_encodeRune (r : Int32) : 1 ≤ (encodeRune r).length ∧ (encodeRune r).length ≤ 4 := by
  simp only [encodeRune]
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp


end Go2Lean.GoString

namespace Go2Lean.Strconv

/-- Go `utf8.ValidRune` on a value of up to 32 bits: a value of 2^31 or more is
a negative `rune` in Go, which is not valid either. -/
def validRuneNat (v : Nat) : Bool := v ≤ 0x10FFFF && !(0xD800 ≤ v && v ≤ 0xDFFF)

/-- Look up a rune in sorted, disjoint pairs of inclusive endpoints. -/
def inRanges (ranges : Array Nat) (key lo hi : Nat) : Bool :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if key < ranges[2 * mid]! then inRanges ranges key lo mid
    else if key > ranges[2 * mid + 1]! then inRanges ranges key (mid + 1) hi
    else true
  else false
termination_by hi - lo
decreasing_by all_goals omega

def isPrintB (r : Int32) : Bool :=
  if r.toInt < 128 then decide (32 ≤ r.toInt ∧ r.toInt ≤ 126)
  else inRanges PrintData.printable r.toInt.toNat 0 (PrintData.printable.size / 2)

def isGraphicB (r : Int32) : Bool :=
  isPrintB r || inRanges PrintData.extra r.toInt.toNat 0 (PrintData.extra.size / 2)

/-- A lower-case hex digit. -/
def hexDigit (n : Nat) : UInt8 := UInt8.ofNat (if n < 10 then 48 + n else 87 + n)

/-- The `k` lower-case hex digits of `v`, the most significant first. -/
def hexDigits (v : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => hexDigit (v / 16 ^ k % 16) :: hexDigits v k

/-- `\xNN` for the byte `b`. -/
def hexEsc (b : Nat) : List UInt8 := [92, 120, hexDigit (b / 16 % 16), hexDigit (b % 16)]

/-- Go's `appendEscapedRune`: the bytes for the rune `r` in a literal with
the quote `quote`. -/
def escapedRune (r : Int32) (quote : UInt8) (asciiOnly graphicOnly : Bool) : List UInt8 :=
  if r = Int32.ofNat quote.toNat ∨ r = 92 then 92 :: GoString.encodeRune r
  else if asciiOnly && decide (r.toInt < 128) && isPrintB r then [UInt8.ofNat r.toInt.toNat]
  else if !asciiOnly && (isPrintB r || graphicOnly && isGraphicB r) then GoString.encodeRune r
  else if r = 7 then [92, 97]
  else if r = 8 then [92, 98]
  else if r = 12 then [92, 102]
  else if r = 10 then [92, 110]
  else if r = 13 then [92, 114]
  else if r = 9 then [92, 116]
  else if r = 11 then [92, 118]
  else if r.toInt < 32 ∨ r = 127 then hexEsc (r.toInt % 256).toNat
  else
    let v := if validRuneNat r.toInt.toNat then r.toInt.toNat else 0xFFFD
    if v < 0x10000 then [92, 117] ++ hexDigits v 4 else [92, 85] ++ hexDigits v 8

/-- The bytes for the rune at byte `i`: `\xNN` for a byte that is not UTF-8. -/
def quotedAt (b : Array UInt8) (quote : UInt8) (asciiOnly graphicOnly : Bool) (p : Nat × Int32) :
    List UInt8 :=
  if (GoString.decodeAt b p.1).2 = 1 ∧ p.2 = 0xFFFD then hexEsc (b.getD p.1 0).toNat
  else escapedRune p.2 quote asciiOnly graphicOnly

/-- Go's `appendQuotedWith` with no `dst`: the quote, each rune, the quote. -/
def quote (b : Array UInt8) (q : UInt8) (asciiOnly graphicOnly : Bool) : List UInt8 :=
  q :: ((GoString.runesFrom b 0).flatMap (quotedAt b q asciiOnly graphicOnly) ++ [q])

end Go2Lean.Strconv
