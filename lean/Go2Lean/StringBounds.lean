/-
Byte lengths for the default proof (#365). After `go_norm`, a contract
about `len(s)` mentions `s.data.size`. Match that expression so the
`grind` step of `go_auto` and `go_verify` can combine the bounds of
successive library calls.
-/
import Go2Lean.Path
import Go2Lean.StringsMore

namespace Go2Lean
namespace Strings

theorem trimPrefix_size_le (s pre : GoString) :
    (trimPrefix s pre).data.size ≤ s.data.size := by
  cases h : hasPrefix s pre with
  | false => simp only [(trimPrefix_spec s pre).2 h, Nat.le_refl]
  | true => exact Nat.le_of_add_left_le (Nat.le_of_eq (trimPrefix_size s pre h))

theorem trimSuffix_size_le (s suf : GoString) :
    (trimSuffix s suf).data.size ≤ s.data.size := by
  cases h : hasSuffix s suf with
  | false => simp only [(trimSuffix_spec s suf).2 h, Nat.le_refl]
  | true => exact Nat.le_of_add_right_le (Nat.le_of_eq (trimSuffix_size s suf h))

/-- Lowercasing can increase the number of bytes outside ASCII. -/
theorem toLower_size_ascii (s : GoString) (h : isAscii s.data.toList = true) :
    (toLower s).data.size = s.data.size := (toLower_ascii s h).2

/-- Replacing a nonempty string by a string no longer than it cannot
increase the length. -/
theorem replace_size_le (s old new : GoString) (n : Int) (hold : old.data.size ≠ 0)
    (hle : new.data.size ≤ old.data.size) : (replace s old new n).data.size ≤ s.data.size := by
  have hl := length_replaceBytes_short s old new n hold hle
  have h := Nat.lt_of_le_of_lt hl s.size_lt
  rw [← Array.length_toList, replace, GoString.ofBytes_data h]
  exact hl

theorem replaceAll_size_le (s old new : GoString) (hold : old.data.size ≠ 0)
    (hle : new.data.size ≤ old.data.size) : (replaceAll s old new).data.size ≤ s.data.size :=
  replace_size_le s old new (-1) hold hle

end Strings

grind_pattern Path.dir_size => (Path.dir s).data.size
grind_pattern Path.clean_size => (Path.clean s).data.size
grind_pattern Path.base_size => (Path.base s).data.size
grind_pattern Strings.trimSpace_size => (Strings.trimSpace s).data.size
grind_pattern Strings.trimPrefix_size_le => (Strings.trimPrefix s pre).data.size
grind_pattern Strings.trimSuffix_size_le => (Strings.trimSuffix s suf).data.size
grind_pattern Strings.toLower_size_ascii => (Strings.toLower s).data.size
grind_pattern Strings.replace_size_le => (Strings.replace s old new n).data.size
grind_pattern Strings.replaceAll_size_le => (Strings.replaceAll s old new).data.size
grind_pattern GoString.size_lt => self.data.size

end Go2Lean
