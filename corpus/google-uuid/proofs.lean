/-
Proofs of the contracts of package uuid.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import uuid_gen

open Go2Lean Std.WP

namespace uuid

theorem invalidLengthError.Error.correct : invalidLengthError.Error.spec := by
  intro err
  go_verify [invalidLengthError.Error]
go_spec invalidLengthError.Error.correct

theorem UUID.Domain'.correct : UUID.Domain'.spec := by
  intro uuid
  go_verify [UUID.Domain']
go_spec UUID.Domain'.correct

theorem Domain.String.correct : Domain.String.spec := by
  intro d
  go_verify [Domain.String]
go_spec Domain.String.correct

theorem xtob.correct : xtob.spec := by
  intro x1 x2
  go_verify [xtob]
go_spec xtob.correct

/-! ## Parse and Validate

Written by hand for the go2lean corpus (`corpus/google-uuid`). `go_verify`
proves most conditions of the two parsers; the facts below give it the rest:
the sizes of the array literals, and a bound on each element of the offsets
literal `[16]int{0, 2, 4, …, 34}` that both functions loop over. -/

/-- The offsets of the 16 pairs of hex digits in
`xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`. -/
abbrev offsets : List Int64 := [0, 2, 4, 6, 9, 11, 14, 16, 19, 21, 24, 26, 28, 30, 32, 34]

theorem offsets_size (h : offsets.length < 2 ^ 63) : (Slice.ofList offsets h).data.size = 16 := rfl
theorem offsets_len (h : offsets.length < 2 ^ 63) : (Slice.ofList offsets h).len = 16 := rfl
theorem zeros_size (h : (List.replicate 16 (0 : UInt8)).length < 2 ^ 63) :
    (Slice.ofList (List.replicate 16 (0 : UInt8)) h).data.size = 16 := rfl
theorem zeros_len (h : (List.replicate 16 (0 : UInt8)).length < 2 ^ 63) :
    (Slice.ofList (List.replicate 16 (0 : UInt8)) h).len = 16 := rfl

attribute [local go_simp] offsets_size offsets_len zeros_size zeros_len

theorem offsets_get' : ∀ k < 16, 0 ≤ (offsets.toArray[k]!).toInt ∧ (offsets.toArray[k]!).toInt ≤ 34 := by
  decide

/-- Each offset, and the byte after it, is in the first 36 bytes. -/
theorem offsets_get (h : offsets.length < 2 ^ 63) (k : Nat) (hk : k < 16) :
    0 ≤ ((Slice.ofList offsets h).data[k]!).toInt ∧ ((Slice.ofList offsets h).data[k]!).toInt ≤ 34 :=
  offsets_get' k hk

set_option hygiene false in
/-- The conditions of `Parse` and `Validate`, after `vcgen`: the steps of
`go_verify`; then the bound of the offset that the loop at the index `i`
reads; then the result of a loop that stops early (`ret`). -/
macro "uuid_vcs" i:ident : tactic => `(tactic| (
  all_goals (try go_nodeep go_fn_inst)
  all_goals (try (go_norm <;> omega))
  all_goals (try go_norm)
  all_goals (try go_clean)
  all_goals (try omega)
  all_goals (try ((repeat' apply And.intro) <;> first | assumption | trivial | omega))
  all_goals (try (have := offsets_get (by decide) ($i).toInt.toNat (by omega)
                  simp only [offsets] at this
                  go_norm <;> omega))
  all_goals (try (rcases ret with _ | r <;> go_norm <;> go_clean <;>
    (repeat' apply And.intro) <;> first | assumption | trivial | omega | (intro; omega)))))

-- A large function: many paths, so more time than the default.
set_option maxHeartbeats 1000000 in
/-- `Parse` does not panic on any string, and a nil error means one of the
four lengths. -/
theorem Parse.correct : Parse.spec := by
  intro s
  vcgen [Parse]
  uuid_vcs i_2
go_spec Parse.correct

theorem Time.UnixTime.correct : Time.UnixTime.spec := by
  intro t
  go_verify [Time.UnixTime]
go_spec Time.UnixTime.correct

theorem UUID.Version'.correct : UUID.Version'.spec := by
  intro uuid
  go_verify [UUID.Version']
go_spec UUID.Version'.correct

theorem IsInvalidLengthError.correct : IsInvalidLengthError.spec := by
  intro err
  go_verify [IsInvalidLengthError]
go_spec IsInvalidLengthError.correct

theorem MustParse.correct : MustParse.spec := by
  intro s
  go_verify [MustParse]
go_spec MustParse.correct

theorem Must.correct : Must.spec := by
  intro uuid err
  go_verify [Must]
go_spec Must.correct

theorem UUID.Variant'.correct : UUID.Variant'.spec := by
  intro uuid
  go_verify [UUID.Variant']
go_spec UUID.Variant'.correct

theorem Variant.String.correct : Variant.String.spec := by
  intro v
  go_verify [Variant.String]
go_spec Variant.String.correct

theorem EnableRandPool.correct : EnableRandPool.spec := by
  intro h0
  go_verify_heap [EnableRandPool]
go_spec EnableRandPool.correct

-- A large function: many paths, so more time than the default.
set_option maxHeartbeats 1000000 in
/-- `Validate` does not panic on any string, and a nil error means one of
the four lengths. -/
theorem Validate.correct : Validate.spec := by
  intro s
  vcgen [Validate]
  uuid_vcs i_1
go_spec Validate.correct

-- A large function: many paths, so more time than the default.
set_option maxHeartbeats 1000000 in
/-- `ParseBytes` does not panic on any byte slice, and a nil error means one
of the four lengths. -/
theorem ParseBytes.correct : ParseBytes.spec := by
  intro b
  vcgen [ParseBytes]
  uuid_vcs i_1
go_spec ParseBytes.correct

-- `encodeHex` writes the 36 characters of the text form: five calls of
-- `hex.Encode`, each with the list-level spec of `Std.hexEncode`, so a longer
-- time than the default.
set_option maxHeartbeats 4000000 in
/-- `encodeHex` does not panic when `dst` has room for 36 bytes, and it keeps
the length of `dst`. -/
theorem encodeHex.correct : encodeHex.spec := by
  intro dst uuid
  go_verify [encodeHex]
go_spec encodeHex.correct

-- The size of the array `var buf [36]byte` is a literal of the model.
attribute [go_simp] Slice.ofList_data_size List.length_replicate

/-- `UUID.String` does not panic on a UUID of 16 bytes, and its text has 36
bytes. -/
theorem UUID.String.correct : UUID.String.spec := by
  intro uuid
  go_verify [UUID.String]
go_spec UUID.String.correct

end uuid
