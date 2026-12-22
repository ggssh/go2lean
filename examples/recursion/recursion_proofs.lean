/-
Proofs of the contracts of package recursion.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.recursion.recursion_gen

open Go2Lean Std.WP

namespace examples.recursion

theorem Gcd.correct_below (bound : Nat) : Gcd.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro a b below
    rw [Gcd]
    try dsimp only
    go_verify [ih]

theorem Gcd.correct : Gcd.spec := fun a b =>
  (Gcd.correct_below (Gcd.measure a b + 1)) a b (Nat.lt_succ_self _)
go_spec Gcd.correct

theorem Sum.correct_below (bound : Nat) : Sum.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n below
    rw [Sum]
    vcgen [ih]
    all_goals (try go_auto)
    -- 2 * (n + r) = n * (n + 1) from 2 * r = (n - 1) * n, with no overflow.
    case vc4 =>
      rename_i hn _ _ r hr
      go_norm
      have h1 : (n.toInt - 1) * (n.toInt - 1 + 1) = n.toInt * n.toInt - n.toInt := by
        rw [Int.sub_add_cancel, Int.sub_mul, Int.one_mul]
      have h2 : n.toInt * (n.toInt + 1) = n.toInt * n.toInt + n.toInt := by
        rw [Int.mul_add, Int.mul_one]
      have h3 : n.toInt * n.toInt ≤ 1000000 * 1000000 :=
        Int.mul_le_mul hn.2 hn.2 hn.1 (by omega)
      have h4 : 0 ≤ n.toInt * n.toInt := Int.mul_nonneg hn.1 hn.1
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      omega

theorem Sum.correct : Sum.spec := fun n =>
  (Sum.correct_below (Sum.measure n + 1)) n (Nat.lt_succ_self _)
go_spec Sum.correct

theorem IsEven.correct_below (bound : Nat) : IsEven.specBelow bound ∧ IsOdd.specBelow bound := by
  induction bound with
  | zero =>
    refine ⟨?_, ?_⟩
    all_goals (intros; omega)
  | succ bound ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · -- IsEven
      intro n below
      rw [IsEven]
      try dsimp only
      go_verify [ih1, ih2]
    · -- IsOdd
      intro n below
      rw [IsOdd]
      try dsimp only
      go_verify [ih1, ih2]

theorem IsEven.correct : IsEven.spec := fun n =>
  (IsEven.correct_below (IsEven.measure n + 1)).1 n (Nat.lt_succ_self _)
go_spec IsEven.correct

theorem IsOdd.correct : IsOdd.spec := fun n =>
  (IsEven.correct_below (IsOdd.measure n + 1)).2 n (Nat.lt_succ_self _)
go_spec IsOdd.correct

theorem Search.correct_below (bound : Nat) : Search.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro a x lo hi below
    rw [Search]
    try dsimp only
    go_verify [ih]

theorem Search.correct : Search.spec := fun a x lo hi =>
  (Search.correct_below (Search.measure a x lo hi + 1)) a x lo hi (Nat.lt_succ_self _)
go_spec Search.correct

theorem Fill.correct_below (bound : Nat) : Fill.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro a i v below
    rw [Fill]
    vcgen [ih]
    all_goals try (go_norm <;> omega)
    -- An element from i: the recursive call set it, or it is a[i].
    case vc7 =>
      rename_i hi hne b hset _ hr k hk
      go_norm
      obtain ⟨hsz, hge, hlt⟩ := hr
      by_cases h : k = i.toInt
      · rw [hlt k ⟨by omega, by omega⟩, hset.2, ite_eq_left (by omega)]
      · exact hge k ⟨by omega, hk.2⟩
    -- An element before i: neither the write nor the call changes it.
    case vc8 =>
      rename_i hi hne b hset _ hr k hk
      go_norm
      obtain ⟨hsz, hge, hlt⟩ := hr
      rw [hlt k ⟨hk.1, by omega⟩, hset.2, ite_eq_right (by omega)]

theorem Fill.correct : Fill.spec := fun a i v =>
  (Fill.correct_below (Fill.measure a i v + 1)) a i v (Nat.lt_succ_self _)
go_spec Fill.correct

theorem Node.Last.correct_below (bound : Nat) : Node.Last.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n below
    rw [Node.Last]
    try dsimp only
    go_verify [ih]

theorem Node.Last.correct : Node.Last.spec := fun n =>
  (Node.Last.correct_below (Node.Last.measure n + 1)) n (Nat.lt_succ_self _)
go_spec Node.Last.correct

theorem Depth.correct_below (bound : Nat) : Depth.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n below
    rw [Depth]
    try dsimp only
    go_verify [ih]

theorem Depth.correct : Depth.spec := fun n =>
  (Depth.correct_below (Depth.measure n + 1)) n (Nat.lt_succ_self _)
go_spec Depth.correct

theorem Collatz.correct_below (bound : Nat) : Collatz.specBelow bound := by
  induction bound with
  | zero =>
    all_goals (intros; omega)
  | succ bound ih =>
    intro n steps below
    rw [Collatz]
    try dsimp only
    go_verify [ih]

theorem Collatz.correct : Collatz.spec := fun n steps =>
  (Collatz.correct_below (Collatz.measure n steps + 1)) n steps (Nat.lt_succ_self _)
go_spec Collatz.correct

end examples.recursion
