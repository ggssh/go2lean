/-
Proofs of the contracts of package url.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Go2Lean.Gen.Url

open Go2Lean Std.WP

namespace Go2Lean.Url

set_option maxHeartbeats 2000000 in
/-- The kernel checks the translated table and bit test for every byte. -/
theorem ishex_eq (c : UInt8) : ishex c = pure (isHex c) := by
  have h : ∀ i : Fin 256, (ishex (.ofFin i)).toOption = some (isHex (.ofFin i)) := by
    decide +kernel
  have hc : (ishex c).toOption = some (isHex c) := h c.toFin
  cases he : ishex c <;> simp [he, Except.toOption] at hc
  rw [hc]; rfl

/-- The port and Go's arithmetic agree on the domain of unhex. -/
theorem unhexByte_eq (c : UInt8) (ok : isHex c = true) :
    unhexByte c = pure (unhex c) := by
  have h : ∀ i : Fin 256, isHex (.ofFin i) = true →
      (unhexByte (.ofFin i)).toOption = some (unhex (.ofFin i)) := by decide +kernel
  have hc : (unhexByte c).toOption = some (unhex c) := h c.toFin ok
  cases he : unhexByte c <;> simp [he, Except.toOption] at hc
  rw [hc]; rfl

private theorem allBytes {P : UInt8 → Prop} (h : ∀ i : Fin 256, P (.ofFin i)) :
    ∀ c : UInt8, P c := fun c => h c.toFin

theorem ishex.correct : ishex.spec := by
  intro c
  rw [ishex_eq]
  vcgen
  all_goals revert c; apply allBytes; decide +kernel
go_spec ishex.correct

theorem unhexByte.correct : unhexByte.spec := by
  intro c
  vcgen [unhexByte]
  all_goals revert c; apply allBytes; decide +kernel
go_spec unhexByte.correct

private theorem escape_decision (mode : encoding) (m : Mode)
    (h : ∀ i : Fin 256, (shouldEscapeByte (.ofFin i) mode).toOption =
      some (shouldEscape (.ofFin i) m)) (c : UInt8) :
    shouldEscapeByte c mode = pure (shouldEscape c m) := by
  have hc : (shouldEscapeByte c mode).toOption = some (shouldEscape c m) := h c.toFin
  cases he : shouldEscapeByte c mode <;> simp [he, Except.toOption] at hc
  rw [hc]; rfl

set_option maxHeartbeats 5000000 in
/-- The translated encodeQueryComponent bit agrees with the query escape decision. -/
theorem shouldEscapeByte_query_eq (c : UInt8) :
    shouldEscapeByte c 32 = pure (shouldEscape c .queryComponent) :=
  escape_decision 32 .queryComponent (by decide +kernel) c

set_option maxHeartbeats 5000000 in
/-- PathEscape uses encodePathSegment, so even a slash must be escaped. -/
theorem shouldEscapeByte_pathSegment_eq (c : UInt8) :
    shouldEscapeByte c 2 = pure (shouldEscape c .pathSegment) :=
  escape_decision 2 .pathSegment (by decide +kernel) c

set_option maxHeartbeats 5000000 in
theorem shouldEscapeByte.correct : shouldEscapeByte.spec := by
  intro c mode
  refine Std.triple_of fun h => ?_
  rcases h with h | h
  · have hm : mode = 32 := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    subst mode
    refine ⟨_, shouldEscapeByte_query_eq c, ?_⟩
    revert c; apply allBytes; decide +kernel
  · have hm : mode = 2 := UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    subst mode
    refine ⟨_, shouldEscapeByte_pathSegment_eq c, ?_⟩
    revert c; apply allBytes; decide +kernel
go_spec shouldEscapeByte.correct

set_option maxHeartbeats 10000000 in
/-- The source switch emits exactly the bytes of the model, including
the query space exception and both uppercase hex digits. -/
theorem escapeByte_eq (c : UInt8) (mode : encoding) (h : mode = 32 ∨ mode = 2) :
    ((escapeByte c mode).toOption.map (fun s => s.data.toList)) =
      some (escape [c] (if mode = 32 then .queryComponent else .pathSegment)) := by
  rcases h with rfl | rfl <;> revert c <;> apply allBytes <;> decide +kernel

theorem escapeByte.correct : escapeByte.spec := by
  intro c mode
  refine Std.triple_of fun h => ?_
  have hm : mode = 32 ∨ mode = 2 := by
    rcases h with h | h
    · left; exact UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
    · right; exact UInt8.toNat_inj.mp (by simp only [UInt8.reduceToNat]; omega)
  have he := escapeByte_eq c mode hm
  cases hr : escapeByte c mode with
  | error e => simp [hr, Except.toOption] at he
  | ok s =>
    simp [hr, Except.toOption] at he
    refine ⟨s, rfl, ?_⟩
    have hl := congrArg List.length he
    simp only [GoString.size, Array.length_toList, escape, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hl ⊢
    rw [hl]
    repeat' first | split | simp
go_spec escapeByte.correct

theorem escapeString.correct : escapeString.spec := by
  intro s mode
  go_verify [escapeString]
go_spec escapeString.correct

end Go2Lean.Url
