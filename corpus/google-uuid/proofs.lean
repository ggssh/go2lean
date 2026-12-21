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

theorem UUID.MarshalText.correct : UUID.MarshalText.spec := by
  intro uuid
  go_verify [UUID.MarshalText]
go_spec UUID.MarshalText.correct

theorem UUID.MarshalBinary.correct : UUID.MarshalBinary.spec := by
  intro uuid
  go_verify [UUID.MarshalBinary]
go_spec UUID.MarshalBinary.correct

theorem UUID.UnmarshalBinary.correct : UUID.UnmarshalBinary.spec := by
  intro uuid data
  go_verify [UUID.UnmarshalBinary]
go_spec UUID.UnmarshalBinary.correct

theorem NullUUID.UnmarshalBinary.correct : NullUUID.UnmarshalBinary.spec := by
  intro nu data
  go_verify [NullUUID.UnmarshalBinary]
go_spec NullUUID.UnmarshalBinary.correct

@[local go_simp] private theorem binaryZeroByte
    (h : (List.replicate 16 (0 : UInt8)).length < 2 ^ 63) (k : Nat) :
    (Slice.ofList (List.replicate 16 (0 : UInt8)) h).data[k]! = 0 := by
  change (List.replicate 16 (0 : UInt8)).toArray[k]! = 0
  rw [List.toArray_replicate]
  exact Slice.getElem!_replicate' (α := UInt8) 16 k

theorem FromBytes.correct : FromBytes.spec := by
  intro b
  go_verify [FromBytes]
go_spec FromBytes.correct

theorem UUID.NodeID.correct : UUID.NodeID.spec := by
  intro uuid
  go_verify [UUID.NodeID]
go_spec UUID.NodeID.correct

set_option maxHeartbeats 4000000 in
theorem Version.String.correct : Version.String.spec := by
  intro v
  have all : ∀ n < 256, (match Version.String n.toUInt8 with
      | .ok text => decide (0 < text.size)
      | .error _ => false) = true := by
    decide +kernel
  have hv := all v.toNat v.toNat_lt
  rw [show v.toNat.toUInt8 = v from by simp [Nat.toUInt8]] at hv
  cases h : Version.String v with
  | error e => simp [h] at hv
  | ok text =>
    simp [h] at hv
    change ⦃ True ⦄ (pure text : GoM GoString) ⦃ fun result => 0 < (result.size : Int) ⦄
    vcgen
    exact Int.ofNat_lt.mpr hv
go_spec Version.String.correct

theorem UUID.Value.correct : UUID.Value.spec := by
  intro uuid
  go_verify [UUID.Value]
go_spec UUID.Value.correct

theorem NullUUID.Value.correct : NullUUID.Value.spec := by
  intro nu
  go_verify [NullUUID.Value]
go_spec NullUUID.Value.correct

/-! ## Round trip through the canonical UUID spelling -/

def hexHi (b : UInt8) := Hex.digit (b >>> 4)
def hexLo (b : UInt8) := Hex.digit (b &&& 15)

/-- The 8-4-4-4-12 spelling, with a hyphen (ASCII 45) between groups. -/
def canonical (u : Slice UInt8) : GoString :=
  GoString.ofList [
    hexHi u.data[0]!, hexLo u.data[0]!,
    hexHi u.data[1]!, hexLo u.data[1]!,
    hexHi u.data[2]!, hexLo u.data[2]!,
    hexHi u.data[3]!, hexLo u.data[3]!, 45,
    hexHi u.data[4]!, hexLo u.data[4]!,
    hexHi u.data[5]!, hexLo u.data[5]!, 45,
    hexHi u.data[6]!, hexLo u.data[6]!,
    hexHi u.data[7]!, hexLo u.data[7]!, 45,
    hexHi u.data[8]!, hexLo u.data[8]!,
    hexHi u.data[9]!, hexLo u.data[9]!, 45,
    hexHi u.data[10]!, hexLo u.data[10]!,
    hexHi u.data[11]!, hexLo u.data[11]!,
    hexHi u.data[12]!, hexLo u.data[12]!,
    hexHi u.data[13]!, hexLo u.data[13]!,
    hexHi u.data[14]!, hexLo u.data[14]!,
    hexHi u.data[15]!, hexLo u.data[15]!] (by simp)

/- The generated lookup table decodes both lower-case digits of every byte. -/
set_option maxHeartbeats 4000000 in
theorem xtob_hex (b : UInt8) : xtob (hexHi b) (hexLo b) = .ok (b, true) := by
  have all : ∀ n < 256, (match xtob (hexHi n.toUInt8) (hexLo n.toUInt8) with | .ok v => v == (n.toUInt8, true) | .error _ => false) = true := by
    decide +kernel
  have h := all b.toNat b.toNat_lt
  rw [show b.toNat.toUInt8 = b from by simp [Nat.toUInt8]] at h
  split at h <;> simp_all

/-- Expose the 16 symbolic bytes. The generated five segment writes and four
hyphens then reduce to the canonical byte sequence, independently of the bytes. -/
theorem string_canonical (u : Slice UInt8) (h : u.data.size = 16) :
    UUID.String u = .ok (canonical u) := by
  rcases u with ⟨⟨xs⟩, hs⟩
  change xs.length = 16 at h
  iterate 16
    cases xs
    · simp at h
    rename_i b xs
  cases xs
  · -- Send Eq.refl directly to the kernel. Elaborator reduction of the
    -- nested slice writes in encodeHex exhausts the default heartbeat budget.
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let some (_, _, rhs) := (← goal.getType).eq? | failure
      goal.assign (← Lean.Meta.mkEqRefl rhs)
  · simp at h

/-- The SQL driver value is the canonical UUID string and the error is nil. -/
theorem value_canonical (u : UUID) (h : u.data.size = 16) :
    UUID.Value u = .ok (.string (canonical u), none) := by
  simp [UUID.Value, string_canonical u h] <;> rfl

private abbrev ParseState := Option (UUID × Option Err) × UUID × Int64
/-- After i iterations there has been no early return, the first i bytes
have been decoded and the remaining bytes still hold their zero value. -/
private def parseState (u : UUID) (i : Nat) : ParseState :=
  (none, Slice.ofList (List.ofFn (fun j : Fin 16 => if j.val < i then u.data[j.val]! else 0))
    (by simp), Int64.ofNat i)

private theorem parseState_end (u : UUID) (h : u.data.size = 16) :
    parseState u 16 = (none, u, 16) := by
  unfold parseState
  congr 2
  cases u with
  | mk a ha =>
    congr 1
    change a.size = 16 at h
    apply List.ext_getElem
    · simp [h]
    · intro i hi hi'
      rw [List.getElem_ofFn, Array.getElem_toList]
      simp only [ite_eq_left (show i < 16 by simpa [h] using hi'), getElem!_pos a i (by simpa using hi')]

/-- Unroll the generated loop by induction on the number of pairs left. -/
private theorem runParseLoop (u : UUID)
    (f : Unit → ParseState → GoM (ForInStep ParseState))
    (k : ParseState → GoM (UUID × Option Err))
    (step : ∀ i : Nat, i < 16 → f () (parseState u i) = .ok (.yield (parseState u (i + 1))))
    (stop : f () (parseState u 16) = .ok (.done (parseState u 16)))
    (finish : k (parseState u 16) = .ok (u, none)) :
    (Lean.Loop.forIn {} (parseState u 0) f >>= k) = .ok (u, none) := by
  suffices ∀ n i : Nat, i + n = 16 → Lean.Loop.forIn {} (parseState u i) f = .ok (parseState u 16) by
    rw [this 16 0 rfl]
    exact finish
  intro n
  induction n with
  | zero =>
    intro i h
    have : i = 16 := by omega
    rw [this, Lean.Loop.forIn_eq_of_monadTail, stop]
    rfl
  | succ n ih =>
    intro i h
    rw [Lean.Loop.forIn_eq_of_monadTail, step i (by omega)]
    exact ih (i + 1) (by omega)

set_option maxHeartbeats 3000000 in
/-- The 36-byte spelling passes the four hyphen checks. Each of its
16 pairs of digits gives back the corresponding byte of the UUID. -/
theorem parse_canonical (u : UUID) (h : u.data.size = 16) :
    Parse (canonical u) = .ok (u, none) := by
  have len : (canonical u).len = 36 := rfl
  have h8 : (canonical u).get 8 = pure 45 := rfl
  have h13 : (canonical u).get 13 = pure 45 := rfl
  have h18 : (canonical u).get 18 = pure 45 := rfl
  have h23 : (canonical u).get 23 = pure 45 := rfl
  simp only [Parse, ite_eq_left len, h8, h13, h18, h23, pure_bind, ne_eq, not_true_eq_false,
    ↓reduceIte, decide_false, Bool.false_eq_true, Gadget.forInLoopWithInvariantAndVariant]
  apply runParseLoop u
  case stop => rfl
  case finish => rw [parseState_end u h]; rfl
  case step =>
    intro i hi
    -- Check the input indices against the parser's table of offsets.
    let xs : Slice Int64 := Slice.ofList offsets
    have digits : (parseState u i).snd.snd < xs.len ∧
        xs.get (parseState u i).snd.snd = pure xs.data[i]! ∧
        (canonical u).get xs.data[i]! = pure (hexHi u.data[i]!) ∧
        (canonical u).get (xs.data[i]! + 1) = pure (hexLo u.data[i]!) := by
      iterate 16
        cases i
        · exact ⟨of_decide_eq_true rfl, rfl, rfl, rfl⟩
        rename_i i
      omega
    rw [ite_eq_left digits.1, digits.2.1, pure_bind, digits.2.2.1, pure_bind,
      digits.2.2.2, pure_bind, xtob_hex]
    -- The generated store sets exactly byte i and increments the index.
    iterate 16
      cases i
      · rfl
      rename_i i
    omega

/-- Every Go UUID has exactly 16 bytes. Formatting it and then parsing
the result returns the same UUID and a nil error. -/
theorem parse_string (u : UUID) (h : u.data.size = 16) :
    (UUID.String u >>= Parse) = .ok (u, none) := by
  rw [string_canonical u h]
  exact parse_canonical u h

end uuid
