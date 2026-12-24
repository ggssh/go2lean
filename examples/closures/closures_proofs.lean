/-
Proofs of the contracts of package closures.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.closures.closures_gen

open Go2Lean Std.WP

namespace examples.closures

theorem Late_get.correct : Late_get.spec := by
  intro t
  go_verify [Late_get]
go_spec Late_get.correct

theorem Late.correct : Late.spec := by
  intro n
  go_verify [Late]
go_spec Late.correct

theorem Score_add.correct : Score_add.spec := by
  intro total x
  go_verify [Score_add]
go_spec Score_add.correct

theorem Score.correct : Score.spec := by
  intro a b
  go_verify [Score]
go_spec Score.correct

theorem Down_visit.correct_below (bound : Nat) : Down_visit.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro calls k below
    rw [Down_visit]
    try dsimp only
    go_verify [ih]

theorem Down_visit.correct : Down_visit.spec := fun calls k =>
  (Down_visit.correct_below (Down_visit.measure calls k + 1)) calls k (Nat.lt_succ_self _)
go_spec Down_visit.correct

theorem Down.correct : Down.spec := by
  intro n
  go_verify [Down]
go_spec Down.correct

theorem Graph_Walk_visit.correct_below {N : Type} [Inhabited N] (bound : Nat) : Graph_Walk_visit.specBelow (N := N) bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro d seen name k below
    rw [Graph_Walk_visit]
    try dsimp only
    vcgen [ih]
    all_goals (try go_auto)
    -- The size of the map after the write is one more only for a new key.
    all_goals
      go_norm
      cases hs : (seen.get? name).isSome <;> simp_all only [forall_const, Bool.false_eq_true, false_implies, true_and, and_true, reduceCtorEq] <;> omega

theorem Graph_Walk_visit.correct : Graph_Walk_visit.spec := by
  intro N _ d seen name k
  exact (Graph_Walk_visit.correct_below (N := N) (Graph_Walk_visit.measure (N := N) d seen name k + 1)) d seen name k (Nat.lt_succ_self _)
go_spec Graph_Walk_visit.correct

theorem Graph.Walk.correct : Graph.Walk.spec := by
  intro N _ d start n
  go_verify [Graph.Walk]
go_spec Graph.Walk.correct

end examples.closures
