/-
Default bufio.Scanner over known bytes. The input must be owned and
immutable, as with a fresh strings.Reader or bytes.Reader. Their Read
returns EOF on a separate call after the last bytes. A general io.Reader
can instead return bytes and EOF together, which affects the size limit.

No custom Buffer, Split or zero-value Scanner. Bytes exposes the current
token for immediate read-only observations. Neither the token nor the
source reader may be used through another alias after Scan.
-/
import Go2Lean.Bufio

open Std.WP

namespace Go2Lean

namespace Bufio

/-- [Go 1.24.11, bufio.ErrTooLong](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L69-L75).
Status: exact sentinel identity and message. -/
@[go_simp] def errTooLong : Option Err :=
  errorsSentinel "bufio.ErrTooLong" (GoString.ofString "bufio.Scanner: token too long")

/-- [Go 1.24.11, MaxScanTokenSize](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L77-L85).
The delimiter must fit too. -/
def maxScanTokenSize : Nat := 64 * 1024

end Bufio

/-- [Go 1.24.11, bufio.Scanner](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L24-L41).
Status: exact for default line scanning under the input assumptions above.
After ErrTooLong only the buffered prefix remains accessible. -/
structure Scanner where
  remaining : List UInt8 := []
  token : Slice UInt8 := default
  tooLong : Bool := false
  deriving Inhabited, DecidableEq, Repr

namespace Scanner

/-- Keep at most one complete line, including its LF. This avoids copying
the entire buffer on every call when scanning many short lines. -/
def window (s : Scanner) : List UInt8 :=
  s.remaining.take (min Bufio.maxScanTokenSize (s.remaining.idxOf 10 + 1))

theorem window_bound (s : Scanner) : s.window.length ≤ Bufio.maxScanTokenSize :=
  Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _)

/-- Go can use all 65536 bytes if the last byte is LF. Without LF
a separate EOF read requires one more byte of room. -/
theorem full_iff (s : Scanner) :
    (s.window.length = Bufio.maxScanTokenSize ∧ 10 ∉ s.window) ↔
      Bufio.maxScanTokenSize ≤ s.remaining.idxOf 10 := by
  let k := min Bufio.maxScanTokenSize (s.remaining.idxOf 10 + 1)
  have hi : s.remaining.idxOf 10 ≤ s.remaining.length := List.idxOf_le_length
  have ha : s.remaining.idxOf 10 =
      if 10 ∈ s.window then s.window.idxOf 10
      else (s.remaining.drop k).idxOf 10 + s.window.length := by
    rw [← List.idxOf_append]
    simp [window, k]
  by_cases h : 10 ∈ s.window
  · rw [ite_eq_left h] at ha
    have := List.idxOf_lt_length_iff.mpr h
    have := s.window_bound
    simp only [h, not_true_eq_false, and_false, false_iff]
    omega
  · rw [ite_eq_right h] at ha
    simp only [h, not_false_eq_true, and_true]
    simp only [window, List.length_take] at ha ⊢
    omega

/-- [Go 1.24.11, ScanLines](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L341-L369).
Use the split function's advance to distinguish an empty line from no
token. When the window is full, an LF is needed before the next read.
After ErrTooLong Go calls the split function with atEOF on a retry. -/
def split (s : Scanner) : Nat × List UInt8 :=
  let w := s.window
  Std.lineSplit w (s.tooLong || decide (w.length < Bufio.maxScanTokenSize))

theorem split_bounds (s : Scanner) :
    s.split.2.length ≤ s.split.1 ∧ s.split.1 ≤ s.window.length := by
  simp only [split, Std.lineSplit]
  repeat' split
  all_goals simp [List.length_take, List.length_dropLast] <;> omega

/-- Without a prior error a full window and no LF are precisely the
conditions for ErrTooLong. A final CR still counts toward the limit. -/
theorem split_zero_iff (s : Scanner) :
    s.split.1 = 0 ↔ s.remaining = [] ∨
      (s.tooLong = false ∧ s.window.length = Bufio.maxScanTokenSize ∧ 10 ∉ s.window) := by
  have hw := window_bound s
  have he : s.window.length = 0 ↔ s.remaining = [] := by
    simp [window, Bufio.maxScanTokenSize]
  by_cases hlf : 10 ∈ s.window
  · have hi := List.idxOf_lt_length_iff.mpr hlf
    have hn : s.remaining ≠ [] := fun h => by have := he.mpr h; omega
    simp [split, Std.lineSplit, hi, hn, hlf]
  · simp only [split, Std.lineSplit, List.idxOf_eq_length hlf, Nat.lt_irrefl, ite_false,
      Bool.or_eq_true, decide_eq_true_eq]
    split <;> cases hb : s.tooLong <;> simp_all <;> omega

/-- A successful split consumes at least one byte even when the token is
empty. On error the unread suffix beyond Go's buffer is inaccessible. -/
def step (s : Scanner) : Bool × Scanner :=
  let t := s.split
  if t.1 = 0 then
    (false, { remaining := s.window, tooLong := s.tooLong || !s.window.isEmpty })
  else
    (true, { remaining := s.remaining.drop t.1, tooLong := s.tooLong
             token := Slice.ofList t.2 (by
               have h := split_bounds s
               have hw := window_bound s
               unfold Bufio.maxScanTokenSize at hw
               unfold t
               omega) })

/-- Even an unsuccessful scan retains at most the buffered prefix. -/
theorem remaining_le (s : Scanner) :
    s.step.2.remaining.length ≤ s.remaining.length := by
  simp only [step]
  split <;> simp only [window, List.length_take, List.length_drop] <;> omega

theorem progress (s : Scanner) (h : s.step.1 = true) :
    s.step.2.remaining.length < s.remaining.length := by
  have hs := (split_bounds s).2
  simp only [window, List.length_take] at hs
  simp only [step] at h ⊢
  split <;> simp_all [List.length_drop] <;> omega

theorem token_data (s : Scanner) : s.step.2.token.data.toList = s.split.2 := by
  have h := (split_bounds s).1
  simp only [step]
  split
  · have he : s.split.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [he]
    rfl
  · simp [Slice.ofList]

theorem error_iff (s : Scanner) :
    s.step.2.tooLong = true ↔ s.tooLong = true ∨
      (s.window.length = Bufio.maxScanTokenSize ∧ 10 ∉ s.window) := by
  simp only [step]
  split
  · rename_i h
    rcases (split_zero_iff s).mp h with h | ⟨_, hw, hn⟩
    · simp [h, window, Bufio.maxScanTokenSize]
    · have hp : s.window.isEmpty = false := by
        apply Bool.eq_false_iff.mpr
        rw [ne_eq, List.isEmpty_iff_length_eq_zero, hw]
        decide
      simp [hp, hw, hn]
  · rename_i h
    rw [split_zero_iff] at h
    cases hb : s.tooLong <;> simp_all

/-- Except for an explicit retry after ErrTooLong, Scan produces a token
exactly when input remains and its first line fits. -/
theorem scan_iff (s : Scanner) :
    s.step.1 = true ↔ s.remaining ≠ [] ∧
      (s.tooLong = true ∨ s.remaining.idxOf 10 < Bufio.maxScanTokenSize) := by
  have h := s.split_zero_iff
  rw [s.full_iff] at h
  simp only [step]
  split <;> cases hb : s.tooLong <;> simp_all
  exact fun hn => h.resolve_left hn

/-- After a failed Scan, the next Scan succeeds precisely when the
failure was a new ErrTooLong. Go then splits the retained prefix at EOF.
An empty scanner with a previous sticky error stays empty. -/
theorem retry_iff (s : Scanner) (h : s.step.1 = false) :
    s.step.2.step.1 = true ↔
      s.tooLong = false ∧ Bufio.maxScanTokenSize ≤ s.remaining.idxOf 10 := by
  have hz : s.split.1 = 0 := by
    simp only [step] at h
    split at h <;> simp_all
  rw [scan_iff, ← s.full_iff]
  rcases s.split_zero_iff.mp hz with he | ⟨ht, hw, hn⟩
  · simp [step, hz, window, he, Bufio.maxScanTokenSize]
  · have hp : s.window ≠ [] := by
      intro he
      rw [he] at hw
      simp [Bufio.maxScanTokenSize] at hw
    simp [step, hz, hp, ht, hw, hn]

/-- A loop that scans twice per iteration makes strict progress when
either scan succeeds, including when the second call fails or retries. -/
theorem two_scans_progress (s : Scanner)
    (h : s.step.1 = true ∨ s.step.2.step.1 = true) :
    s.step.2.step.2.remaining.length < s.remaining.length := by
  rcases h with h | h
  · exact Nat.lt_of_le_of_lt s.step.2.remaining_le (s.progress h)
  · exact Nat.lt_of_lt_of_le (s.step.2.progress h) s.remaining_le

end Scanner

namespace Std

/-- [Go 1.24.11, NewScanner](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L87-L95).
Status: assumption. The argument is the full unread contents of a fresh,
non-nil strings.Reader or bytes.Reader. -/
def bufioNewScanner (input : Slice UInt8) : GoM (Option Scanner) :=
  pure (some { remaining := input.data.toList })

@[spec] theorem bufioNewScanner_spec (input : Slice UInt8) :
    ⦃ True ⦄ bufioNewScanner input
    ⦃ fun r => r = some { remaining := input.data.toList } ⦄ :=
  triple_pure rfl

/-- [Go 1.24.11, Scan](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L139-L240).
Status: exact for default ScanLines on the readers above. -/
def scannerScan (s : Scanner) : GoM (Bool × Scanner) := pure s.step

@[spec] theorem scannerScan_spec (s : Scanner) :
    ⦃ True ⦄ scannerScan s
    ⦃ fun r => r = s.step ∧ r.2.token.data.toList = s.split.2 ∧
        (r.1 = true ↔ s.remaining ≠ [] ∧
          (s.tooLong = true ∨ s.remaining.idxOf 10 < Bufio.maxScanTokenSize)) ∧
        r.2.remaining.length ≤ s.remaining.length ∧
        (r.1 = true → r.2.remaining.length < s.remaining.length) ∧
        (r.2.tooLong = true ↔ s.tooLong = true ∨
          Bufio.maxScanTokenSize ≤ s.remaining.idxOf 10) ⦄ := by
  refine triple_pure ⟨rfl, s.token_data, s.scan_iff, s.remaining_le, s.progress, ?_⟩
  rw [s.error_iff, s.full_iff]

@[spec] def scannerScanP (p : Option Scanner) : GoM (Bool × Option Scanner) := do
  let s ← Ptr.get p
  let (ok, next) ← scannerScan s
  return (ok, some next)

@[go_simp] theorem scannerScanP_nil :
    scannerScanP none = .error (.panic "invalid memory address or nil pointer dereference") := rfl

/-- [Go 1.24.11, Scanner.Text](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L112-L116).
Status: exact. The immutable string retains the token bytes across scans. -/
def scannerText (s : Scanner) : GoString := GoString.ofSlice s.token

@[simp, go_simp] theorem scannerText_data (s : Scanner) :
    (scannerText s).data = s.token.data := rfl

/-- [Go 1.24.11, Scanner.Bytes](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L105-L110).
Status: assumption. Observe contents immediately, without escaping or
mutating the token, inspecting capacity or comparing the slice to nil. -/
def scannerBytes (s : Scanner) : Slice UInt8 := s.token

@[simp, go_simp] theorem scannerBytes_eq (s : Scanner) : scannerBytes s = s.token := rfl

/-- [Go 1.24.11, Scanner.Err](https://github.com/golang/go/blob/go1.24.11/src/bufio/scan.go#L97-L103).
Status: exact. EOF is hidden and ErrTooLong persists. -/
def scannerErr (s : Scanner) : Option Err := if s.tooLong then Bufio.errTooLong else none

@[simp, go_simp] theorem scannerErr_none_iff (s : Scanner) :
    scannerErr s = none ↔ s.tooLong = false := by
  cases h : s.tooLong <;> simp [scannerErr, h, Bufio.errTooLong]

@[simp, go_simp] theorem scannerErr_tooLong_iff (s : Scanner) :
    Err.isSentinel (scannerErr s) "bufio.ErrTooLong" = s.tooLong := by
  cases h : s.tooLong <;> simp [scannerErr, h, Bufio.errTooLong]

end Std
end Go2Lean
