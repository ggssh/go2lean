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

end Go2Lean.Url
