/-
Models of the `strings` functions that take a function of a rune (issue #45).

A Go `func(rune) bool` is a Lean function `Int32 → GoM Bool` (see
`Go2Lean.Funcs`). Each model walks over the runes of the string, as `for i, c
:= range s` does: a byte that is not valid UTF-8 is the rune U+FFFD with a
width of one byte. The spec of each model has the facts about the function
value as a hypothesis: `∀ c, (f c).Returns` (each call returns a value, and a
contract reads the value as `GoM.valueD (f c) false`).

| Go | Model |
|---|---|
| `strings.IndexFunc(s, f)` | `Std.stringsIndexFunc` |
| `strings.LastIndexFunc(s, f)` | `Std.stringsLastIndexFunc` |
| `strings.TrimLeftFunc(s, f)` | `Std.stringsTrimLeftFunc` |
| `strings.TrimRightFunc(s, f)` | `Std.stringsTrimRightFunc` |
| `strings.TrimFunc(s, f)` | `Std.stringsTrimFunc` |
| `strings.Map(mapping, s)` | `Std.stringsMap` |
| `strings.FieldsFunc(s, f)` | `Std.stringsFieldsFunc` |

`strings.IndexFunc` and `strings.TrimLeftFunc` read the runes from the start,
and stop at the first match and the first non-match, respectively.
`strings.LastIndexFunc` and `strings.TrimRightFunc` read from the end with
`utf8.DecodeLastRuneInString` (`Strings.decodeLastAt`).
`strings.Map` and `strings.FieldsFunc` call the function on each rune.

The registered `_exact_spec` theorems give the trim and field results as
pure functions of the bytes and predicate. The original `_spec` theorems
remain available to the `bytes` models. All seven specs require a total
callback. The size bound for `Map` reserves four output bytes per input
byte. See `internal/diff/strcallbacks_test.go` for malformed UTF-8,
adjacent separators, dropped runes and invalid mapping results.
-/
import Go2Lean.Funcs
import Go2Lean.StringsMore

open Std.WP

set_option linter.unusedVariables false

namespace Go2Lean

namespace Strings

/-! ## The runes, from the end of a string -/

/-- Go `utf8.RuneStart(b)`: the byte is not a continuation byte.
[Go 1.24.11, src/unicode/utf8/utf8.go:437](https://github.com/golang/go/blob/go1.24.11/src/unicode/utf8/utf8.go#L437) -/
def runeStart (b : UInt8) : Bool := b.toNat / 64 != 2

/-- Go `utf8.DecodeLastRuneInString(s[0:e])` for a string `s` of the bytes
`b`, and `1 ≤ e ≤ b.size`: the last rune, and its width.
[Go 1.24.11, src/unicode/utf8/utf8.go:293–323](https://github.com/golang/go/blob/go1.24.11/src/unicode/utf8/utf8.go#L293-L323) -/
def decodeLastAt (b : Array UInt8) (e : Nat) : Int32 × Nat :=
  let c := (b.getD (e - 1) 0).toNat
  if c < 0x80 then (Int32.ofNat c, 1)
  else
    let lim := e - 4
    let start :=
      match (List.range (e - 1 - lim)).find? (fun j => runeStart (b.getD (e - 2 - j) 0)) with
      | some j => e - 2 - j
      | none => lim - 1
    let d := GoString.decodeAt (b.extract start e) 0
    if start + d.2 != e then (0xFFFD, 1) else d

/-- The runes of the bytes `b` from the end, as `strings.LastIndexFunc` reads
them: the index of the first byte of each rune, and the rune. `e` is the end
of the bytes that are not read yet. -/
def lastRunesFrom (b : Array UInt8) : Nat → List (Nat × Int32)
  | 0 => []
  | e + 1 =>
    let p := decodeLastAt b (e + 1)
    let w := min (max p.2 1) (e + 1)
    (e + 1 - w, p.1) :: lastRunesFrom b (e + 1 - w)
termination_by e => e
decreasing_by omega

/-- The runes of `s` as `strings.LastIndexFunc` reads them, from the end. -/
def lastRunes (s : GoString) : List (GoInt × Int32) :=
  (lastRunesFrom s.data s.data.size).map fun (i, r) => (Int64.ofNat i, r)

theorem lastRunesFrom_lt (b : Array UInt8) (e : Nat) :
    ∀ x ∈ lastRunesFrom b e, x.1 < e := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    match e with
    | 0 => simp [lastRunesFrom]
    | e + 1 =>
      rw [lastRunesFrom]
      intro x hx
      simp only [List.mem_cons] at hx
      have h1 : 1 ≤ min (max (decodeLastAt b (e + 1)).2 1) (e + 1) := by omega
      rcases hx with rfl | hx
      · simp only; omega
      · exact Nat.lt_trans (ih _ (by omega) x hx) (by omega)

theorem lastRunesFrom_pairwise (b : Array UInt8) (e : Nat) :
    (lastRunesFrom b e).Pairwise (fun x y => y.1 < x.1) := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    match e with
    | 0 => simp [lastRunesFrom]
    | e + 1 =>
      rw [lastRunesFrom]
      have h1 : 1 ≤ min (max (decodeLastAt b (e + 1)).2 1) (e + 1) := by omega
      refine List.Pairwise.cons (fun y hy => ?_) (ih _ (by omega))
      have := lastRunesFrom_lt b _ y hy
      simpa using this

theorem runesFrom_lt (b : Array UInt8) (i : Nat) :
    ∀ x ∈ GoString.runesFrom b i, i ≤ x.1 ∧ x.1 < b.size := by
  rw [GoString.runesFrom]
  split
  · rename_i h
    have h1 : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨Nat.le_refl _, h⟩
    · have := runesFrom_lt b (i + max (GoString.decodeAt b i).2 1) x hx
      exact ⟨by omega, this.2⟩
  · simp
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

theorem runesFrom_pairwise (b : Array UInt8) (i : Nat) :
    (GoString.runesFrom b i).Pairwise (fun x y => x.1 < y.1) := by
  rw [GoString.runesFrom]
  split
  · rename_i h
    have h1 : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _
    refine List.Pairwise.cons (fun y hy => ?_) (runesFrom_pairwise b _)
    have := runesFrom_lt b _ y hy
    simp only; omega
  · simp
termination_by b.size - i
decreasing_by have : 1 ≤ max (GoString.decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-! ## Find the first rune where the test is `truth` -/

/-- The index of the first rune of `l` where `f c = truth`, and stop there. -/
def findRuneM (f : Int32 → GoM Bool) (truth : Bool) : List (Nat × Int32) → GoM (Option Nat)
  | [] => pure none
  | (i, c) :: l => do
    let b ← f c
    if b == truth then pure (some i) else findRuneM f truth l

/-- `findRuneM` for a test that is a function. -/
def findRune (p : Int32 → Bool) (l : List (Nat × Int32)) : Option Nat :=
  (l.find? (fun e => p e.2)).map (·.1)

theorem findRuneM_ok (f : Int32 → GoM Bool) (truth : Bool) (l : List (Nat × Int32))
    (h : ∀ c, (f c).Returns) :
    findRuneM f truth l = pure (findRune (fun c => GoM.valueD (f c) false == truth) l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨i, c⟩ := e
    obtain ⟨b, hb⟩ := h c
    have hv : GoM.valueD (f c) false = b := GoM.valueD_eq_of hb
    have e1 : findRuneM f truth ((i, c) :: l) =
        if b == truth then pure (some i) else findRuneM f truth l := by
      simp only [findRuneM, hb, bind, Except.bind, pure, Except.pure]
    rw [e1]
    simp only [findRune, List.find?_cons, hv]
    by_cases hbt : (b == truth) = true
    · simp [hbt, pure, Except.pure]
    · simp only [hbt]
      rw [ih]
      simp [findRune]

theorem findRuneM_ok_true (f : Int32 → GoM Bool) (l : List (Nat × Int32)) (h : ∀ c, (f c).Returns) :
    findRuneM f true l = pure (findRune (fun c => GoM.valueD (f c) false) l) := by
  rw [findRuneM_ok f true l h]
  congr 2

/-- The first rune where the test is true: the order of the list tells which
runes come before it. -/
theorem find_spec {R : Nat × Int32 → Nat × Int32 → Prop} (hR : ∀ a b, R a b → ¬ R b a)
    (p : Int32 → Bool) (l : List (Nat × Int32)) (hl : l.Pairwise R) (i : Nat)
    (h : findRune p l = some i) :
    ∃ c, (i, c) ∈ l ∧ p c = true ∧ ∀ e ∈ l, R e (i, c) → p e.2 = false := by
  simp only [findRune, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hx
  rw [List.find?_eq_some_iff_append] at hx
  obtain ⟨hpx, as, bs, hl', hnot⟩ := hx
  refine ⟨x.2, hmem, by simpa using hpx, fun e he hRe => ?_⟩
  rw [hl'] at hl he
  rw [List.pairwise_append] at hl
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · simpa using hnot e he
  · exact absurd hRe (hR _ _ hRe)
  · have := (List.pairwise_cons.1 hl.2.1).1 e he
    exact absurd hRe (hR _ _ this)

theorem findRune_lt (p : Int32 → Bool) (l : List (Nat × Int32)) (i : Nat) (h : findRune p l = some i) :
    ∃ c, (i, c) ∈ l := by
  simp only [findRune, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x.2, List.mem_of_find?_eq_some hx⟩

theorem find_none (p : Int32 → Bool) (l : List (Nat × Int32)) (h : findRune p l = none) :
    ∀ e ∈ l, p e.2 = false := by
  simp only [findRune, Option.map_eq_none_iff, List.find?_eq_none] at h
  intro e he
  simpa using h e he


/-- The result of `IndexFunc`: the byte index, or -1. -/
def idxOpt : Option Nat → GoInt
  | some i => Int64.ofNat i
  | none => -1

/-- The runes with the byte index as a Go integer. -/
def asRunes (l : List (Nat × Int32)) : List (GoInt × Int32) :=
  l.map fun (i, r) => (Int64.ofNat i, r)

theorem runes_eq (s : GoString) : s.runes = asRunes (GoString.runesFrom s.data 0) := rfl

theorem lastRunes_eq (s : GoString) : lastRunes s = asRunes (lastRunesFrom s.data s.data.size) := rfl

theorem asRunes_forall (l : List (Nat × Int32)) (hlt : ∀ x ∈ l, x.1 < 2 ^ 63) (Q : Int → Int32 → Prop) :
    (∀ e ∈ asRunes l, Q e.1.toInt e.2) ↔ ∀ x ∈ l, Q x.1 x.2 := by
  simp only [asRunes, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h x hx
    have := h _ x hx rfl
    rwa [Go2Lean.Std.toInt_ofNat_lt _ (hlt x hx)] at this
  · rintro h e x hx rfl
    show Q (Int64.ofNat x.1).toInt x.2
    rw [Go2Lean.Std.toInt_ofNat_lt _ (hlt x hx)]
    exact h x hx

theorem mem_asRunes (l : List (Nat × Int32)) (x : Nat × Int32) (hx : x ∈ l) :
    (Int64.ofNat x.1, x.2) ∈ asRunes l := by
  simp only [asRunes, List.mem_map]
  exact ⟨x, hx, rfl⟩

/-- The result of `IndexFunc` and `LastIndexFunc` on the runes `l`, in the
order of `rel`: no rune before the result has the test true. -/
theorem indexFunc_post (s : GoString) (p : Int32 → Bool) (l : List (Nat × Int32))
    (rel : Int → Int → Prop) (hasym : ∀ a b, rel a b → ¬ rel b a)
    (hlt : ∀ x ∈ l, x.1 < s.size) (hw : l.Pairwise (fun x y => rel x.1 y.1)) :
    let r : GoInt := idxOpt (findRune p l)
    (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
    (r.toInt = -1 → ∀ e ∈ asRunes l, p e.2 = false) ∧
    (0 ≤ r.toInt → ∃ c, (r, c) ∈ asRunes l ∧ p c = true ∧
        ∀ e ∈ asRunes l, rel e.1.toInt r.toInt → p e.2 = false) := by
  intro r
  have hsz := s.size_lt
  have hsz' : s.size = s.data.size := rfl
  have hlt2 : ∀ x ∈ l, x.1 < 2 ^ 63 := fun x hx => by have := hlt x hx; omega
  simp only [r, idxOpt]
  split
  · rename_i i hi
    obtain ⟨c, hc, hpc, hb⟩ := find_spec (R := fun x y => rel x.1 y.1)
      (fun a b h h' => hasym _ _ h h') p l hw i hi
    have hi' : i < s.size := hlt _ hc
    have hr : (Int64.ofNat i).toInt = i := Go2Lean.Std.toInt_ofNat_lt i (by omega)
    rw [hr]
    refine ⟨⟨by omega, by omega⟩, fun h => by omega, fun _ => ⟨c, mem_asRunes l (i, c) hc, hpc, ?_⟩⟩
    rw [asRunes_forall l hlt2 (fun j c' => rel j i → p c' = false)]
    intro x hx hrel
    exact hb x hx hrel
  · rename_i hn
    have hm : (-1 : Int64).toInt = -1 := by decide
    rw [hm]
    refine ⟨⟨by omega, by omega⟩, fun _ => ?_, fun h => by omega⟩
    rw [asRunes_forall l hlt2 (fun j c' => p c' = false)]
    exact find_none p l hn

end Strings

namespace Std

open Strings

/-- Go `strings.IndexFunc(s, f)`: the byte index of the first rune where `f`
is true, or -1. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:912–932](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L912-L932) -/
def stringsIndexFunc (s : GoString) (f : Int32 → GoM Bool) : GoM GoInt := do
  let r ← findRuneM f true (GoString.runesFrom s.data 0)
  pure (idxOpt r)

/-- Go `strings.LastIndexFunc(s, f)`: the byte index of the last rune where
`f` is true, or -1. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:918–946](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L918-L946) -/
def stringsLastIndexFunc (s : GoString) (f : Int32 → GoM Bool) : GoM GoInt := do
  let r ← findRuneM f true (lastRunesFrom s.data s.data.size)
  pure (idxOpt r)

@[spec] theorem stringsIndexFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsIndexFunc s f
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
        (r.toInt = -1 → ∀ e ∈ s.runes, GoM.valueD (f e.2) false = false) ∧
        (0 ≤ r.toInt → ∃ c, (r, c) ∈ s.runes ∧ GoM.valueD (f c) false = true ∧
          ∀ e ∈ s.runes, e.1.toInt < r.toInt → GoM.valueD (f e.2) false = false) ⦄ := by
  apply triple_of
  intro h
  have hlt : ∀ x ∈ GoString.runesFrom s.data 0, x.1 < s.size := fun x hx => (runesFrom_lt _ _ x hx).2
  have hp := indexFunc_post s (fun c => GoM.valueD (f c) false) _ (· < ·)
    (fun a b h h' => by omega) hlt ((runesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))
  refine ⟨_, ?_, by simpa [runes_eq] using hp⟩
  simp only [stringsIndexFunc, findRuneM_ok_true f _ h, bind, Except.bind, pure, Except.pure]

@[spec] theorem stringsLastIndexFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsLastIndexFunc s f
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
        (r.toInt = -1 → ∀ e ∈ Strings.lastRunes s, GoM.valueD (f e.2) false = false) ∧
        (0 ≤ r.toInt → ∃ c, (r, c) ∈ Strings.lastRunes s ∧ GoM.valueD (f c) false = true ∧
          ∀ e ∈ Strings.lastRunes s, r.toInt < e.1.toInt → GoM.valueD (f e.2) false = false) ⦄ := by
  apply triple_of
  intro h
  have hlt : ∀ x ∈ lastRunesFrom s.data s.data.size, x.1 < s.size :=
    fun x hx => lastRunesFrom_lt _ _ x hx
  have hp := indexFunc_post s (fun c => GoM.valueD (f c) false) _ (fun a b => b < a)
    (fun a b h h' => by omega) hlt ((lastRunesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))
  refine ⟨_, ?_, by simpa [lastRunes_eq] using hp⟩
  simp only [stringsLastIndexFunc, findRuneM_ok_true f _ h, bind, Except.bind, pure, Except.pure]

/-! ## TrimLeftFunc, TrimRightFunc and TrimFunc -/

/-- `strings.TrimLeftFunc` from the first rune where the test is false: the
bytes from there, or "" if there is none. -/
def trimLeftOf (s : GoString) (o : Option Nat) : GoString :=
  GoString.ofBytes (s.data.toList.drop (o.getD s.size))

/-- The width that `strings.TrimRightFunc` adds to the index `i` of the last
rune where the test is false: Go decodes the rune at `i` from the start. -/
def trimWidth (s : GoString) (i : Nat) : Nat :=
  if 0x80 ≤ (s.data.getD i 0).toNat then max (GoString.decodeAt s.data i).2 1 else 1

/-- `strings.TrimRightFunc` to the end of the last rune where the test is
false: the bytes up to there, or "" if there is none. -/
def trimRightOf (s : GoString) (o : Option Nat) : GoString :=
  match o with
  | none => GoString.ofBytes []
  | some i => GoString.ofBytes (s.data.toList.take (min (i + trimWidth s i) s.size))

theorem findRuneM_ok_false (f : Int32 → GoM Bool) (l : List (Nat × Int32)) (h : ∀ c, (f c).Returns) :
    findRuneM f false l = pure (findRune (fun c => !GoM.valueD (f c) false) l) := by
  rw [findRuneM_ok f false l h]
  congr 2

/-- Go `strings.TrimLeftFunc(s, f)`: remove the runes where `f` is true from
the start. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:883–889](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L883-L889) -/
def stringsTrimLeftFunc (s : GoString) (f : Int32 → GoM Bool) : GoM GoString := do
  let r ← findRuneM f false (GoString.runesFrom s.data 0)
  pure (trimLeftOf s r)

/-- Go `strings.TrimRightFunc(s, f)`: remove the runes where `f` is true from
the end. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:893–902](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L893-L902) -/
def stringsTrimRightFunc (s : GoString) (f : Int32 → GoM Bool) : GoM GoString := do
  let r ← findRuneM f false (lastRunesFrom s.data s.data.size)
  pure (trimRightOf s r)

/-- Go `strings.TrimFunc(s, f)`: `TrimRightFunc(TrimLeftFunc(s, f), f)`. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:906–908](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L906-L908) -/
def stringsTrimFunc (s : GoString) (f : Int32 → GoM Bool) : GoM GoString := do
  let t ← stringsTrimLeftFunc s f
  stringsTrimRightFunc t f

/-- Keep the suffix beginning at the first rune rejected by the predicate. -/
def trimLeftResult (s : GoString) (p : Int32 → Bool) : GoString :=
  trimLeftOf s (findRune (fun c => !p c) (GoString.runesFrom s.data 0))

/-- Keep the prefix through the final rejected rune, including its whole encoding. -/
def trimRightResult (s : GoString) (p : Int32 → Bool) : GoString :=
  trimRightOf s (findRune (fun c => !p c) (lastRunesFrom s.data s.data.size))

theorem stringsTrimLeftFunc_eq (s : GoString) (f : Int32 → GoM Bool) (h : ∀ c, (f c).Returns) :
    stringsTrimLeftFunc s f = .ok (trimLeftResult s (fun c => GoM.valueD (f c) false)) := by
  unfold stringsTrimLeftFunc
  rw [findRuneM_ok_false f _ h]
  rfl

theorem stringsTrimRightFunc_eq (s : GoString) (f : Int32 → GoM Bool) (h : ∀ c, (f c).Returns) :
    stringsTrimRightFunc s f = .ok (trimRightResult s (fun c => GoM.valueD (f c) false)) := by
  unfold stringsTrimRightFunc
  rw [findRuneM_ok_false f _ h]
  rfl

theorem stringsTrimFunc_eq (s : GoString) (f : Int32 → GoM Bool) (h : ∀ c, (f c).Returns) :
    stringsTrimFunc s f = .ok (trimRightResult (trimLeftResult s (fun c => GoM.valueD (f c) false))
      (fun c => GoM.valueD (f c) false)) := by
  unfold stringsTrimFunc
  rw [stringsTrimLeftFunc_eq s f h]
  exact stringsTrimRightFunc_eq _ f h

theorem stringsTrimLeftFunc_aux (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimLeftFunc s f
    ⦃ fun r => ∃ k, k ≤ s.size ∧ r.data.toList = s.data.toList.drop k ∧
        (∀ e ∈ s.runes, e.1.toInt < k → GoM.valueD (f e.2) false = true) ∧
        (k < s.size → ∃ c, (Int64.ofNat k, c) ∈ s.runes ∧ GoM.valueD (f c) false = false) ⦄ := by
  apply triple_of
  intro h
  have hlt : ∀ x ∈ GoString.runesFrom s.data 0, x.1 < s.size := fun x hx => (runesFrom_lt _ _ x hx).2
  have hp := indexFunc_post s (fun c => !GoM.valueD (f c) false) _ (· < ·)
    (fun a b h h' => by omega) hlt ((runesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))
  have hsz := s.size_lt
  have hsz' : s.size = s.data.size := rfl
  refine ⟨trimLeftOf s (findRune (fun c => !GoM.valueD (f c) false) (GoString.runesFrom s.data 0)), ?_, ?_⟩
  · simp only [stringsTrimLeftFunc, findRuneM_ok_false f _ h, bind, Except.bind, pure, Except.pure]
  · rw [runes_eq]
    rcases hfi : findRune (fun c => !GoM.valueD (f c) false) (GoString.runesFrom s.data 0) with _ | i
    · simp only [hfi, idxOpt] at hp
      obtain ⟨_, h2, -⟩ := hp
      have hm : (-1 : Int64).toInt = -1 := by decide
      refine ⟨s.size, Nat.le_refl _, ?_, ?_, fun h => absurd h (Nat.lt_irrefl _)⟩
      · simp [trimLeftOf, GoString.ofBytes_data (l := s.data.toList.drop s.size) (by simp only [List.length_drop, Array.length_toList]; omega)]
      · intro e he hl
        have := h2 (by rw [hm]) e he
        simpa using this
    · simp only [hfi, idxOpt] at hp
      obtain ⟨⟨h0, h1⟩, -, h3⟩ := hp
      have hi := findRune_lt _ _ _ hfi
      have hr : (Int64.ofNat i).toInt = i := Go2Lean.Std.toInt_ofNat_lt i (by obtain ⟨c, hc⟩ := hi; have := hlt _ hc; omega)
      rw [hr] at h0 h1 h3
      obtain ⟨c, hc, hpc, hb⟩ := h3 (by omega)
      refine ⟨i, by omega, ?_, ?_, fun _ => ⟨c, hc, by simpa using hpc⟩⟩
      · simp [trimLeftOf, GoString.ofBytes_data (l := s.data.toList.drop i) (by simp only [List.length_drop, Array.length_toList]; omega)]
      · intro e he hl
        have := hb e he hl
        simpa using this

theorem trimWidth_pos (s : GoString) (i : Nat) : 1 ≤ trimWidth s i := by
  unfold trimWidth
  split
  · exact Nat.le_max_right _ _
  · exact Nat.le_refl _

theorem stringsTrimRightFunc_aux (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimRightFunc s f
    ⦃ fun r => ∃ k, k ≤ s.size ∧ r.data.toList = s.data.toList.take k ∧
        (∀ e ∈ Strings.lastRunes s, k ≤ e.1.toInt → GoM.valueD (f e.2) false = true) ∧
        (0 < k → ∃ e ∈ Strings.lastRunes s, e.1.toInt < k ∧ GoM.valueD (f e.2) false = false) ∧
        (k = 0 → ∀ e ∈ Strings.lastRunes s, GoM.valueD (f e.2) false = true) ⦄ := by
  apply triple_of
  intro h
  have hlt : ∀ x ∈ lastRunesFrom s.data s.data.size, x.1 < s.size :=
    fun x hx => lastRunesFrom_lt _ _ x hx
  have hp := indexFunc_post s (fun c => !GoM.valueD (f c) false) _ (fun a b => b < a)
    (fun a b h h' => by omega) hlt ((lastRunesFrom_pairwise _ _).imp (fun h => by exact_mod_cast h))
  have hsz := s.size_lt
  have hsz' : s.size = s.data.size := rfl
  refine ⟨trimRightOf s (findRune (fun c => !GoM.valueD (f c) false) (lastRunesFrom s.data s.data.size)),
    ?_, ?_⟩
  · simp only [stringsTrimRightFunc, findRuneM_ok_false f _ h, bind, Except.bind, pure, Except.pure]
  · rw [lastRunes_eq]
    rcases hfi : findRune (fun c => !GoM.valueD (f c) false) (lastRunesFrom s.data s.data.size) with _ | i
    · simp only [hfi, idxOpt] at hp
      obtain ⟨_, h2, -⟩ := hp
      have hm : (-1 : Int64).toInt = -1 := by decide
      have hall : ∀ e ∈ asRunes (lastRunesFrom s.data s.data.size), GoM.valueD (f e.2) false = true := by
        intro e he
        have := h2 (by rw [hm]) e he
        simpa using this
      refine ⟨0, Nat.zero_le _, ?_, fun e he _ => hall e he, fun h => absurd h (Nat.lt_irrefl _),
        fun _ e he => hall e he⟩
      simp [trimRightOf, GoString.ofBytes_data]
    · simp only [hfi, idxOpt] at hp
      obtain ⟨⟨h0, h1⟩, -, h3⟩ := hp
      have hi := findRune_lt _ _ _ hfi
      have his : i < s.size := by obtain ⟨c, hc⟩ := hi; exact hlt _ hc
      have hr : (Int64.ofNat i).toInt = i := Go2Lean.Std.toInt_ofNat_lt i (by omega)
      rw [hr] at h0 h1 h3
      obtain ⟨c, hc, hpc, hb⟩ := h3 (by omega)
      have hw := trimWidth_pos s i
      refine ⟨min (i + trimWidth s i) s.size, by omega, ?_, ?_, ?_, fun h => by omega⟩
      · simp [trimRightOf, GoString.ofBytes_data (l := s.data.toList.take (min (i + trimWidth s i) s.size))
          (by simp only [List.length_take, Array.length_toList]; omega)]
      · intro e he hl
        have := hb e he (by omega)
        simpa using this
      · intro _
        refine ⟨(Int64.ofNat i, c), hc, ?_, by simpa using hpc⟩
        simp only [hr]; omega

theorem stringsTrimLeftFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimLeftFunc s f
    ⦃ fun r => r.size ≤ s.size ∧ ∃ k, k ≤ s.size ∧ r.data.toList = s.data.toList.drop k ∧
        (∀ e ∈ s.runes, e.1.toInt < k → GoM.valueD (f e.2) false = true) ∧
        (k < s.size → ∃ c, (Int64.ofNat k, c) ∈ s.runes ∧ GoM.valueD (f c) false = false) ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, k, hk, hd, h3, h4⟩ := GoM.ok_of_triple (stringsTrimLeftFunc_aux s f) h
  refine ⟨r, hr, ?_, k, hk, hd, h3, h4⟩
  have := congrArg List.length hd
  simp only [GoString.size, List.length_drop, Array.length_toList] at this ⊢
  omega

@[spec] theorem stringsTrimLeftFunc_exact_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimLeftFunc s f
    ⦃ fun r => r = trimLeftResult s (fun c => GoM.valueD (f c) false) ∧
        r.size ≤ s.size ∧ ∃ k, k ≤ s.size ∧ r.data.toList = s.data.toList.drop k ∧
        (∀ e ∈ s.runes, e.1.toInt < k → GoM.valueD (f e.2) false = true) ∧
        (k < s.size → ∃ c, (Int64.ofNat k, c) ∈ s.runes ∧ GoM.valueD (f c) false = false) ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, post⟩ := GoM.ok_of_triple (stringsTrimLeftFunc_spec s f) h
  exact ⟨r, hr, Except.ok.inj (hr.symm.trans (stringsTrimLeftFunc_eq s f h)), post⟩

theorem stringsTrimRightFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimRightFunc s f
    ⦃ fun r => r.size ≤ s.size ∧ ∃ k, k ≤ s.size ∧ r.data.toList = s.data.toList.take k ∧
        (∀ e ∈ Strings.lastRunes s, k ≤ e.1.toInt → GoM.valueD (f e.2) false = true) ∧
        (0 < k → ∃ e ∈ Strings.lastRunes s, e.1.toInt < k ∧ GoM.valueD (f e.2) false = false) ∧
        (k = 0 → ∀ e ∈ Strings.lastRunes s, GoM.valueD (f e.2) false = true) ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, k, hk, hd, h3, h4, h5⟩ := GoM.ok_of_triple (stringsTrimRightFunc_aux s f) h
  refine ⟨r, hr, ?_, k, hk, hd, h3, h4, h5⟩
  have := congrArg List.length hd
  simp only [GoString.size, List.length_take, Array.length_toList] at this ⊢
  omega

@[spec] theorem stringsTrimRightFunc_exact_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimRightFunc s f
    ⦃ fun r => r = trimRightResult s (fun c => GoM.valueD (f c) false) ∧
        r.size ≤ s.size ∧ ∃ k, k ≤ s.size ∧ r.data.toList = s.data.toList.take k ∧
        (∀ e ∈ Strings.lastRunes s, k ≤ e.1.toInt → GoM.valueD (f e.2) false = true) ∧
        (0 < k → ∃ e ∈ Strings.lastRunes s, e.1.toInt < k ∧ GoM.valueD (f e.2) false = false) ∧
        (k = 0 → ∀ e ∈ Strings.lastRunes s, GoM.valueD (f e.2) false = true) ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, post⟩ := GoM.ok_of_triple (stringsTrimRightFunc_spec s f) h
  exact ⟨r, hr, Except.ok.inj (hr.symm.trans (stringsTrimRightFunc_eq s f h)), post⟩

theorem stringsTrimFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimFunc s f
    ⦃ fun r => r.size ≤ s.size ∧ ∃ a b, s.data.toList = a ++ r.data.toList ++ b ⦄ := by
  apply triple_of
  intro h
  obtain ⟨t, ht, k1, hk1, hd1, -⟩ := GoM.ok_of_triple (stringsTrimLeftFunc_aux s f) h
  obtain ⟨r, hr, k2, hk2, hd2, -⟩ := GoM.ok_of_triple (stringsTrimRightFunc_aux t f) h
  refine ⟨r, ?_, ?_, s.data.toList.take k1, (s.data.toList.drop k1).drop k2, ?_⟩
  · simp only [stringsTrimFunc, ht, hr, bind, Except.bind]; rfl
  · have h1 := congrArg List.length hd1
    have h2 := congrArg List.length hd2
    simp only [List.length_drop, List.length_take, Array.length_toList] at h1 h2
    simp only [GoString.size] at hk1 hk2 ⊢
    omega
  · rw [hd2, hd1, List.append_assoc, List.take_append_drop, List.take_append_drop]

@[spec] theorem stringsTrimFunc_exact_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsTrimFunc s f
    ⦃ fun r => r = trimRightResult (trimLeftResult s (fun c => GoM.valueD (f c) false)) (fun c => GoM.valueD (f c) false) ∧
        r.size ≤ s.size ∧ ∃ a b, s.data.toList = a ++ r.data.toList ++ b ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, post⟩ := GoM.ok_of_triple (stringsTrimFunc_spec s f) h
  exact ⟨r, hr, Except.ok.inj (hr.symm.trans (stringsTrimFunc_eq s f h)), post⟩

/-! ## Map -/

/-- `strings.Map` on the runes `l`: calls `f` on each rune, and drops the runes
where it gives a negative value. -/
def mapRunesM (f : Int32 → GoM Int32) : List Int32 → GoM (List UInt8)
  | [] => pure []
  | c :: l => do
    let r ← f c
    let rest ← mapRunesM f l
    pure ((if r.toInt < 0 then [] else GoString.encodeRune r) ++ rest)

/-- The bytes of `strings.Map` for a mapping that is a function. -/
def mapBytes (g : Int32 → Int32) (l : List Int32) : List UInt8 :=
  (l.map fun c => if (g c).toInt < 0 then [] else GoString.encodeRune (g c)).flatten

theorem mapRunesM_ok (f : Int32 → GoM Int32) (l : List Int32) (h : ∀ c, (f c).Returns) :
    mapRunesM f l = pure (mapBytes (fun c => GoM.valueD (f c) 0) l) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨r, hr⟩ := h c
    have hv : GoM.valueD (f c) 0 = r := GoM.valueD_eq_of hr
    have hv' : GoM.valueD (Except.ok r : GoM Int32) 0 = r := rfl
    simp only [mapRunesM, hr, ih, bind, Except.bind, pure, Except.pure, mapBytes, List.map_cons,
      List.flatten_cons, hv']

theorem length_mapBytes (g : Int32 → Int32) (l : List Int32) : (mapBytes g l).length ≤ 4 * l.length := by
  induction l with
  | nil => simp [mapBytes]
  | cons c l ih =>
    simp only [mapBytes, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    have := (GoString.length_encodeRune (g c)).2
    by_cases hh : (g c).toInt < 0
    · simp only [hh, ite_true, List.length_nil, Nat.zero_add]; omega
    · simp only [hh, ite_false]; omega

/-- Go `strings.Map(mapping, s)`: the runes of `s` changed by `mapping`; a
negative value drops the rune. A real program runs out of memory before the
length gets to 2^63; the model panics there. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:528–585](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L528-L585) -/
def stringsMap (f : Int32 → GoM Int32) (s : GoString) : GoM GoString := do
  let l ← mapRunesM f (s.runes.map (·.2))
  if h : l.length < 2 ^ 63 then pure ⟨l.toArray, by simpa using h⟩
  else throw (.panic "strings.Map: the string is too long")

@[spec] theorem stringsMap_spec (f : Int32 → GoM Int32) (s : GoString) :
    ⦃ (∀ c, (f c).Returns) ∧ 4 * s.size < 2 ^ 63 ⦄ stringsMap f s
    ⦃ fun r => r.data.toList = mapBytes (fun c => GoM.valueD (f c) 0) (s.runes.map (·.2)) ∧
        r.size ≤ 4 * s.size ⦄ := by
  apply triple_of
  rintro ⟨h, hs⟩
  have hl := length_mapBytes (fun c => GoM.valueD (f c) 0) (s.runes.map (·.2))
  have hr := GoString.size_runeSlice_le' s
  simp only [List.length_map] at hl
  have hlt : (mapBytes (fun c => GoM.valueD (f c) 0) (s.runes.map (·.2))).length < 2 ^ 63 := by
    have : s.size = s.data.size := rfl
    omega
  refine ⟨⟨(mapBytes (fun c => GoM.valueD (f c) 0) (s.runes.map (·.2))).toArray, by simpa using hlt⟩, ?_, ?_, ?_⟩
  · simp only [stringsMap, mapRunesM_ok f _ h, bind, Except.bind, pure, Except.pure, hlt, dite_true]
  · simp
  · simp only [GoString.size, List.size_toArray]
    omega

/-! ## FieldsFunc -/

/-- The spans `(start, end)` of the fields: the runs of runes where the test is
false. `st` is the start of the current run. -/
def fieldSpans (p : Int32 → Bool) (n : Nat) : Option Nat → List (Nat × Int32) → List (Nat × Nat)
  | st, [] => match st with
    | some a => [(a, n)]
    | none => []
  | st, (i, c) :: l =>
    if p c then (match st with | some a => [(a, i)] | none => []) ++ fieldSpans p n none l
    else fieldSpans p n (some (st.getD i)) l

/-- `fieldSpans` with a call of `f` on each rune. -/
def fieldSpansM (f : Int32 → GoM Bool) (n : Nat) : Option Nat → List (Nat × Int32) → GoM (List (Nat × Nat))
  | st, [] => pure (match st with
    | some a => [(a, n)]
    | none => [])
  | st, (i, c) :: l => do
    let b ← f c
    if b then do
      let rest ← fieldSpansM f n none l
      pure ((match st with | some a => [(a, i)] | none => []) ++ rest)
    else fieldSpansM f n (some (st.getD i)) l

theorem fieldSpansM_ok (f : Int32 → GoM Bool) (n : Nat) (h : ∀ c, (f c).Returns) :
    ∀ (l : List (Nat × Int32)) (st : Option Nat),
      fieldSpansM f n st l = pure (fieldSpans (fun c => GoM.valueD (f c) false) n st l) := by
  intro l
  induction l with
  | nil => intro st; rfl
  | cons e l ih =>
    intro st
    obtain ⟨i, c⟩ := e
    obtain ⟨b, hb⟩ := h c
    have hv : GoM.valueD (f c) false = b := GoM.valueD_eq_of hb
    have hv' : GoM.valueD (Except.ok b : GoM Bool) false = b := rfl
    cases b with
    | true =>
      simp only [fieldSpansM, fieldSpans, hb, hv', ih, bind, Except.bind, pure, Except.pure, ite_true]
    | false =>
      simp only [fieldSpansM, fieldSpans, hb, hv', ih, bind, Except.bind, pure, Except.pure]
      simp

theorem fieldSpans_spec (p : Int32 → Bool) (n : Nat) :
    ∀ (l : List (Nat × Int32)) (st : Option Nat), l.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ l, x.1 < n) → (∀ a, st = some a → a < n ∧ ∀ x ∈ l, a < x.1) →
      (fieldSpans p n st l).length ≤ l.length + (if st.isSome then 1 else 0) ∧
      ∀ sp ∈ fieldSpans p n st l, sp.1 < sp.2 ∧ sp.2 ≤ n := by
  intro l
  induction l with
  | nil =>
    intro st _ _ hst
    cases st with
    | none => simp [fieldSpans]
    | some a =>
      have := (hst a rfl).1
      simp [fieldSpans, this]
  | cons e l ih =>
    intro st hw hlt hst
    obtain ⟨i, c⟩ := e
    have hw' := List.pairwise_cons.1 hw
    have hi : i < n := hlt (i, c) (by simp)
    have hlt' : ∀ x ∈ l, x.1 < n := fun x hx => hlt x (by simp [hx])
    simp only [fieldSpans]
    split
    · have ih' := ih none hw'.2 hlt' (by intro a ha; cases ha)
      cases st with
      | none =>
        simp only [List.nil_append, List.length_cons]
        refine ⟨by simp at ih' ⊢; omega, ih'.2⟩
      | some a =>
        have ha := hst a rfl
        have hai : a < i := ha.2 (i, c) (by simp)
        refine ⟨?_, ?_⟩
        · simp only [List.singleton_append, List.length_cons, Option.isSome_some, ite_true]
          simp at ih'
          omega
        · intro sp hsp
          simp only [List.singleton_append, List.mem_cons] at hsp
          rcases hsp with rfl | hsp
          · exact ⟨hai, Nat.le_of_lt hi⟩
          · exact ih'.2 sp hsp
    · have ih' := ih (some (st.getD i)) hw'.2 hlt' (by
        intro a ha
        cases st with
        | none =>
          simp only [Option.getD_none, Option.some.injEq] at ha
          subst ha
          exact ⟨hi, fun x hx => hw'.1 x hx⟩
        | some a' =>
          simp only [Option.getD_some, Option.some.injEq] at ha
          subst ha
          have := hst _ rfl
          exact ⟨this.1, fun x hx => this.2 x (by simp [hx])⟩)
      refine ⟨?_, ih'.2⟩
      have := ih'.1
      simp only [List.length_cons, Option.isSome_some, ite_true] at this ⊢
      split <;> simp <;> omega

/-- The fields of the spans: the bytes of each span. -/
def fieldsOfSpans (s : GoString) (sp : List (Nat × Nat)) : Slice GoString :=
  if h : (sp.map fun (a, e) => GoString.ofBytes ((s.data.toList.drop a).take (e - a))).length < 2 ^ 63 then
    ⟨(sp.map fun (a, e) => GoString.ofBytes ((s.data.toList.drop a).take (e - a))).toArray, by simpa using h⟩
  else default

/-- Go `strings.FieldsFunc(s, f)`: the parts of `s` between the runes where `f`
is true, with no empty part. Status: exact under the spec precondition.
[Go 1.24.11, src/strings/strings.go:437–479](https://github.com/golang/go/blob/go1.24.11/src/strings/strings.go#L437-L479) -/
def stringsFieldsFunc (s : GoString) (f : Int32 → GoM Bool) : GoM (Slice GoString) := do
  let sp ← fieldSpansM f s.data.size none (GoString.runesFrom s.data 0)
  pure (fieldsOfSpans s sp)

/-- The fields in order, with the original bytes even for malformed UTF-8. -/
def fieldsResult (s : GoString) (p : Int32 → Bool) : Slice GoString :=
  fieldsOfSpans s (fieldSpans p s.data.size none (GoString.runesFrom s.data 0))

theorem stringsFieldsFunc_eq (s : GoString) (f : Int32 → GoM Bool) (h : ∀ c, (f c).Returns) :
    stringsFieldsFunc s f = .ok (fieldsResult s (fun c => GoM.valueD (f c) false)) := by
  unfold stringsFieldsFunc
  rw [fieldSpansM_ok f _ h]
  rfl

theorem stringsFieldsFunc_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsFieldsFunc s f
    ⦃ fun r => r.size ≤ s.size ∧
        ∀ i : Int, 0 ≤ i ∧ i < r.size →
          0 < (r.at! i.toNat).size ∧ (r.at! i.toNat).data.toList <:+: s.data.toList ⦄ := by
  apply triple_of
  intro h
  have hsz := s.size_lt
  have hsz' : s.size = s.data.size := rfl
  have hb : ∀ x ∈ GoString.runesFrom s.data 0, x.1 < s.data.size := fun x hx => (runesFrom_lt _ _ x hx).2
  have hsp := fieldSpans_spec (fun c => GoM.valueD (f c) false) s.data.size (GoString.runesFrom s.data 0) none
    (runesFrom_pairwise _ _) hb (by intro a ha; cases ha)
  have hlen := GoString.length_runesFrom s.data 0
  generalize hS : fieldSpans (fun c => GoM.valueD (f c) false) s.data.size none (GoString.runesFrom s.data 0) = S at hsp
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero] at hsp
  have hlt : (S.map fun (a, e) => GoString.ofBytes ((s.data.toList.drop a).take (e - a))).length < 2 ^ 63 := by
    simp only [List.length_map]; omega
  refine ⟨fieldsOfSpans s S, ?_, ?_⟩
  · simp only [stringsFieldsFunc, fieldSpansM_ok f _ h, hS, bind, Except.bind, pure, Except.pure]
  · have hmem : ∀ g ∈ (fieldsOfSpans s S).data.toList, 0 < g.size ∧ g.data.toList <:+: s.data.toList := by
      intro g hg
      simp only [fieldsOfSpans, hlt, dite_true, List.toList_toArray, List.mem_map] at hg
      obtain ⟨⟨a, e⟩, hse, rfl⟩ := hg
      obtain ⟨h1, h2⟩ := hsp.2 (a, e) hse
      simp only at h1 h2
      have hd : (GoString.ofBytes ((s.data.toList.drop a).take (e - a))).data.toList =
          (s.data.toList.drop a).take (e - a) :=
        GoString.ofBytes_data (by simp only [List.length_take, List.length_drop, Array.length_toList]; omega)
      refine ⟨?_, by rw [hd]; exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
      have := congrArg List.length hd
      simp only [GoString.size, Array.length_toList, List.length_take, List.length_drop] at this ⊢
      omega
    refine ⟨?_, fun i ⟨h0, hi⟩ => hmem _ ?_⟩
    · unfold fieldsOfSpans
      split
      · simp only [Slice.size, List.size_toArray, List.length_map]; omega
      · rename_i hn; exact absurd hlt hn
    · exact (mem_iff_at (fieldsOfSpans s S) _).2 ⟨i, ⟨h0, hi⟩, rfl⟩

@[spec] theorem stringsFieldsFunc_exact_spec (s : GoString) (f : Int32 → GoM Bool) :
    ⦃ ∀ c, (f c).Returns ⦄ stringsFieldsFunc s f
    ⦃ fun r => r = fieldsResult s (fun c => GoM.valueD (f c) false) ∧
        r.size ≤ s.size ∧
        ∀ i : Int, 0 ≤ i ∧ i < r.size →
          0 < (r.at! i.toNat).size ∧ (r.at! i.toNat).data.toList <:+: s.data.toList ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, post⟩ := GoM.ok_of_triple (stringsFieldsFunc_spec s f) h
  exact ⟨r, hr, Except.ok.inj (hr.symm.trans (stringsFieldsFunc_eq s f h)), post⟩

end Std

end Go2Lean
