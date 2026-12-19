/- Direct calls to the bufio split functions. The translator treats the
returned token as a view of data, like the results of bytes.Cut. -/
import Go2Lean.Bytes
import Go2Lean.Errors

open Std.WP

namespace Go2Lean.Std

/-- A successful split consumes at most the available input. -/
@[go_simp] def splitResult (data : Slice UInt8) (r : Int64 × Slice UInt8 × Option Err) : Prop :=
  (0 ≤ r.1.toInt ∧ r.1.toInt ≤ (data.size : Int)) ∧ r.2.2 = none

/-- Go slices data[:1] unless the buffer is empty at EOF. On empty input
before EOF the operation depends on capacity, which Slice does not track. -/
def bufioScanBytes (data : Slice UInt8) (eof : Bool) : GoM (Int64 × Slice UInt8 × Option Err) :=
  if data.size = 0 then
    if eof then pure (0, default, none) else throw (.panic "slice bounds out of range")
  else pure (1, Slice.ofList (data.data.toList.take 1) (by
    have := List.length_take_le 1 data.data.toList
    omega), none)

@[spec] theorem bufioScanBytes_spec (data : Slice UInt8) (eof : Bool) :
    ⦃ data.size ≠ 0 ∨ eof = true ⦄ bufioScanBytes data eof
    ⦃ fun r => splitResult data r ∧ r.1.toInt = if data.size = 0 then 0 else 1 ⦄ := by
  vcgen [bufioScanBytes]
  all_goals simp_all [splitResult] <;> try omega
  have h : data.data.size ≠ 0 := by simpa using ‹¬ data.data = #[]›
  unfold Slice.size
  omega

/-- Drop exactly one trailing CR, including on a final unterminated line. -/
def lineToken (data : Slice UInt8) (n : Nat) : Slice UInt8 :=
  let line := data.data.toList.take n
  let token := if line.getLast? == some 13 then line.dropLast else line
  Slice.ofList token (by
    have h : line.length < 2 ^ 63 := by
      simp only [line, List.length_take, Array.length_toList]
      have := data.size_lt
      omega
    unfold token
    split <;> simp [List.length_dropLast] <;> omega)

/-- Go bufio.ScanLines consumes the LF, but keeps it out of the token. -/
def bufioScanLines (data : Slice UInt8) (eof : Bool) : GoM (Int64 × Slice UInt8 × Option Err) :=
  let i := data.data.toList.idxOf 10
  if i < data.size then pure (Int64.ofNat (i + 1), lineToken data i, none)
  else if eof then pure (data.len, lineToken data data.size, none)
  else pure (0, default, none)

@[spec] theorem bufioScanLines_spec (data : Slice UInt8) (eof : Bool) :
    ⦃ True ⦄ bufioScanLines data eof ⦃ splitResult data ⦄ := by
  have hs : data.size < 2 ^ 63 := data.size_lt
  have small (n : Nat) (h : n ≤ data.size) : (Int64.ofNat n).toInt = n := by
    simp only [Int64.toInt_ofNat', Int64.size]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have size_eq : data.size = data.data.size := rfl
  vcgen [bufioScanLines]
  all_goals simp only [splitResult, Slice.toInt_len, Int64.toInt_zero, and_true] <;> try omega
  rw [small _ (by omega)]
  omega

end Go2Lean.Std
