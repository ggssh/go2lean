/-!
# Bounded quantifiers are decidable

A contract quantifier ranges over the mathematical integers, so `decide`
cannot decide it. Contracts nearly always bound the variable, as in
`exists i int :: 0 <= i && i < len(xs) && P(i)`. These instances decide the
bounded forms that the translator writes (issue #149), so that `go2lean
refute` and `run-diff` can evaluate them. They change no proof: they only
give `Decidable` instances to propositions that had none.
-/
namespace Go2Lean

theorem bounded_exists_iff (lo hi : Int) (P : Int → Prop) :
    (∃ i : Int, (lo ≤ i ∧ i < hi) ∧ P i) ↔ ∃ k : Nat, k < (hi - lo).toNat ∧ P (lo + k) := by
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, hp⟩
    refine ⟨(i - lo).toNat, by omega, ?_⟩
    have : lo + ((i - lo).toNat : Int) = i := by omega
    rw [this]; exact hp
  · rintro ⟨k, hk, hp⟩
    exact ⟨lo + k, ⟨by omega, by omega⟩, hp⟩

theorem bounded_forall_iff (lo hi : Int) (P : Int → Prop) :
    (∀ i : Int, (lo ≤ i ∧ i < hi) → P i) ↔ ∀ k : Nat, k < (hi - lo).toNat → P (lo + k) := by
  constructor
  · intro h k hk
    exact h (lo + k) ⟨by omega, by omega⟩
  · intro h i ⟨h1, h2⟩
    have := h (i - lo).toNat (by omega)
    have e : lo + ((i - lo).toNat : Int) = i := by omega
    rw [e] at this; exact this

instance boundedExistsDec (lo hi : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∃ i : Int, (lo ≤ i ∧ i < hi) ∧ P i) :=
  decidable_of_iff _ (bounded_exists_iff lo hi P).symm

instance boundedForallDec (lo hi : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ i : Int, (lo ≤ i ∧ i < hi) → P i) :=
  decidable_of_iff _ (bounded_forall_iff lo hi P).symm

end Go2Lean
