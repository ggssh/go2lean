/-
Models of the `slices` functions that take a comparison or an equality
function (issues #45 and #60).

| Go | Model |
|---|---|
| `slices.MaxFunc(s, cmp)`, `slices.MinFunc(s, cmp)` | `Std.slicesMaxFunc`, `Std.slicesMinFunc`: Go's loop; a panic for an empty slice |
| `slices.IsSortedFunc(s, cmp)` | `Std.slicesIsSortedFunc`: Go's loop, from the end |
| `slices.EqualFunc(s1, s2, eq)` | `Std.slicesEqualFunc` |
| `slices.CompareFunc(s1, s2, cmp)` | `Std.slicesCompareFunc`: the first `cmp` that is not 0, as Go gives it |
| `slices.CompactFunc(s, eq)` | `Std.slicesCompactFunc`: an append function on `s`, as `slices.Compact` |
| `slices.BinarySearchFunc(s, t, cmp)` | `Std.slicesBinarySearchFunc`: the loop of `sort.Search` |
| `sort.SliceIsSorted(a, less)` | `Std.sortSliceIsSorted`: `IsSortedFunc` with `less` |
| `sort.IsSorted(T(x))` | `Std.sortSliceIsSorted` with the less function of `T`, as `sort.Sort` |
| `sort.Reverse(T(x))` in `sort.Sort`, `sort.Stable`, `sort.IsSorted` | `Std.revLess`: the less function with its arguments swapped |
| `sort.Find(n, cmp)` | `Std.sortFind`: the loop of `sort.Search` |

Each model calls the function value on the same arguments, in the same
order, as Go. Its spec has the hypothesis that each call returns a value
(`GoM.Returns`), and states the result with `c x y`, the value of the call
(`GoM.valueD (cmp x y) 0`). A fact about the order of the result also has
the hypothesis that `c` gives a strict weak order (`IsSWO`): `c x y < 0` for
`MinFunc` and `IsSortedFunc`, and `0 < c x y` for `MaxFunc`. For
`cmp.Compare` of a key these are simp lemmas (`isSWO_compare`,
`isSWO_compare_gt`).
-/
import Go2Lean.Funcs
import Go2Lean.SlicesOrd

open Std.WP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Go2Lean
namespace Std

variable {α β γ : Type}

@[simp, go_simp] theorem compare_gt_iff [GoOrdered γ] (x y : γ) : 0 < (compare x y).toInt ↔ y < x := by
  have := compare_spec x y
  constructor
  · intro h
    have h2 : (compare x y).toInt = 1 := by omega
    exact this.2.2.2.1 h2
  · intro h
    have := this.2.2.2.2 h
    omega

@[simp, go_simp] theorem compare_eq_zero_iff [GoOrdered γ] (x y : γ) : (compare x y).toInt = 0 ↔ x = y :=
  (compare_spec x y).2.2.1

@[simp, go_simp] theorem compare_ge_neg_one [GoOrdered γ] (x y : γ) : -1 ≤ (compare x y).toInt :=
  (compare_spec x y).1.1

@[simp, go_simp] theorem compare_le_one [GoOrdered γ] (x y : γ) : (compare x y).toInt ≤ 1 :=
  (compare_spec x y).1.2

@[simp, go_simp] theorem isSWO_ordered_flip [GoOrdered γ] (k : α → γ) :
    IsSWO (fun x y => k y < k x) :=
  ⟨fun x y h h' => GoOrdered.lt_irrefl _ (GoOrdered.lt_trans _ _ _ h h'),
   fun x y z h1 h2 =>
    (GoOrdered.not_lt_iff_le _ _).2 (GoOrdered.le_trans
      ((GoOrdered.not_lt_iff_le _ _).1 h2) ((GoOrdered.not_lt_iff_le _ _).1 h1))⟩

@[simp, go_simp] theorem isSWO_compare_gt [GoOrdered γ] (k : α → γ) :
    IsSWO (fun x y => 0 < (compare (k x) (k y)).toInt) := by
  simp only [compare_gt_iff]; exact isSWO_ordered_flip k

/-! ## MaxFunc, MinFunc -/

/-- The loop of `MaxFunc` and `MinFunc`: `m = y` if `sel y m`. -/
def selFold (sel : α → α → Bool) (m : α) (l : List α) : α :=
  l.foldl (fun m y => if sel y m then y else m) m

theorem selFold_mem (sel : α → α → Bool) (m : α) (l : List α) :
    selFold sel m l = m ∨ selFold sel m l ∈ l := by
  induction l generalizing m with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    simp only [selFold, List.foldl_cons] at ih ⊢
    rcases ih (if sel y m then y else m) with h | h
    · rw [h]; split
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem selFold_best (sel : α → α → Bool) (h : IsSWO (fun x y => sel x y = true)) (m : α) (l : List α) :
    ∀ z ∈ m :: l, sel z (selFold sel m l) = false := by
  have nf : ∀ a b, ¬ (sel a b = true) → sel a b = false := fun a b hab => by simpa using hab
  induction l generalizing m with
  | nil =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact nf _ _ (h.irrefl z)
  | cons y ys ih =>
    have hs : selFold sel m (y :: ys) = selFold sel (if sel y m then y else m) ys := rfl
    rw [hs]
    intro z hz
    by_cases hy : sel y m = true
    · simp only [hy, ↓reduceIte]
      have hyr := ih y y List.mem_cons_self
      rcases List.mem_cons.1 hz with e | hz'
      · rw [e]; exact nf _ _ (h.2 _ _ _ (by simp [hyr]) (h.1 _ _ hy))
      · rcases List.mem_cons.1 hz' with e | hz''
        · rw [e]; exact hyr
        · exact ih y z (List.mem_cons_of_mem _ hz'')
    · simp only [hy, Bool.false_eq_true, ↓reduceIte]
      have hmr := ih m m List.mem_cons_self
      rcases List.mem_cons.1 hz with e | hz'
      · rw [e]; exact hmr
      · rcases List.mem_cons.1 hz' with e | hz''
        · rw [e]; exact nf _ _ (h.2 _ _ _ (by simp [hmr]) hy)
        · exact ih m z (List.mem_cons_of_mem _ hz'')

/-- Go's loop of `MaxFunc` and `MinFunc`: `m = y` if `keep(cmp(y, m))`. -/
def selFoldM (cmp : α → α → GoM GoInt) (keep : Int → Bool) (m : α) : List α → GoM α
  | [] => pure m
  | y :: ys => do
    let c ← cmp y m
    selFoldM cmp keep (if keep c.toInt then y else m) ys

theorem selFoldM_ok (cmp : α → α → GoM GoInt) (keep : Int → Bool) (S : List α)
    (hS : ∀ x ∈ S, ∀ y ∈ S, (cmp x y).Returns) (l : List α) (hl : ∀ y ∈ l, y ∈ S) (m : α) (hm : m ∈ S) :
    selFoldM cmp keep m l = pure (selFold (fun y m => keep (GoM.valueD (cmp y m) 0).toInt) m l) := by
  induction l generalizing m with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨c, hc⟩ := hS y (hl y List.mem_cons_self) m hm
    have hv : GoM.valueD (cmp y m) 0 = c := GoM.valueD_eq_of hc
    have hm' : (if keep c.toInt then y else m) ∈ S := by
      split
      · exact hl y List.mem_cons_self
      · exact hm
    simp only [selFoldM, hc, bind, Except.bind, pure, Except.pure]
    rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ hm']
    simp only [selFold, List.foldl_cons, hv]; rfl

/-- Go `slices.MaxFunc(s, cmp)`. It panics for an empty slice.
[Go 1.24.11, src/slices/sort.go:109–120](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L109-L120).
Status: assumption (total, effect-free callback). -/
def slicesMaxFunc (s : Slice α) (cmp : α → α → GoM GoInt) : GoM α :=
  match s.data.toList with
  | [] => throw (.panic "slices.MaxFunc: empty list")
  | x :: xs => selFoldM cmp (fun c => decide (0 < c)) x xs

/-- Go `slices.MinFunc(s, cmp)`. It panics for an empty slice.
[Go 1.24.11, src/slices/sort.go:79–90](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L79-L90).
Status: assumption (total, effect-free callback). -/
def slicesMinFunc (s : Slice α) (cmp : α → α → GoM GoInt) : GoM α :=
  match s.data.toList with
  | [] => throw (.panic "slices.MinFunc: empty list")
  | x :: xs => selFoldM cmp (fun c => decide (c < 0)) x xs

@[go_simp] theorem slicesMaxFunc_empty (s : Slice α) (cmp : α → α → GoM GoInt) (h : s.size = 0) :
    slicesMaxFunc s cmp = .error (.panic "slices.MaxFunc: empty list") := by
  have hn : s.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.size] using h)
  rw [slicesMaxFunc, hn]
  rfl

@[go_simp] theorem slicesMinFunc_empty (s : Slice α) (cmp : α → α → GoM GoInt) (h : s.size = 0) :
    slicesMinFunc s cmp = .error (.panic "slices.MinFunc: empty list") := by
  have hn : s.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.size] using h)
  rw [slicesMinFunc, hn]
  rfl

/-- Left-to-right selection from a nonempty list. A tie keeps the earlier
element because the update tests a strict comparison. -/
def selectFirst [Inhabited α] (sel : α → α → Bool) : List α → α
  | [] => default
  | x :: xs => selFold sel x xs

/-- If no later element improves on the first, that exact element wins,
including when distinct values have the same comparison key. -/
theorem selectFirst_of_best [Inhabited α] (sel : α → α → Bool) (x : α) (xs : List α)
    (h : ∀ y ∈ xs, sel y x = false) : selectFirst sel (x :: xs) = x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    simp only [selectFirst, selFold, List.foldl_cons, hy, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem selFunc_spec [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt) (keep : Int → Bool) (msg : String)
    (hp : s.size ≠ 0 ∧ ∀ x ∈ s.data.toList, ∀ y ∈ s.data.toList, (cmp x y).Returns) :
    ∃ r, (match s.data.toList with
      | [] => (throw (GoError.panic msg) : GoM α)
      | x :: xs => selFoldM cmp keep x xs) = pure r ∧
      r = selectFirst (fun y m => keep (GoM.valueD (cmp y m) 0).toInt) s.data.toList ∧
      (∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = r) ∧
      (IsSWO (fun x y => keep (GoM.valueD (cmp x y) 0).toInt = true) →
        ∀ i : Int, 0 ≤ i ∧ i < s.size → keep (GoM.valueD (cmp (s.at! i.toNat) r) 0).toInt = false) := by
  obtain ⟨hne, hret⟩ := hp
  have hm := fun v => mem_iff_at s v
  split
  · rename_i h
    exact absurd (by simpa [Slice.size] using congrArg List.length h) hne
  · rename_i x xs h
    have hS : ∀ y ∈ xs, y ∈ s.data.toList := fun y hy => by rw [h]; exact List.mem_cons_of_mem _ hy
    have hx : x ∈ s.data.toList := by rw [h]; exact List.mem_cons_self
    refine ⟨_, selFoldM_ok cmp keep _ hret xs hS x hx, by rw [h]; rfl, (hm _).1 ?_, fun hswo i hi => ?_⟩
    · rcases selFold_mem (fun y m => keep (GoM.valueD (cmp y m) 0).toInt) x xs with e | e
      · rw [e]; exact hx
      · exact hS _ e
    · have := at_mem s i hi
      rw [h] at this
      exact selFold_best _ hswo x xs _ this

/-- `slices.MaxFunc`: the result is an element of `s`, and if `0 < c x y` is
a strict weak order ("`x` is more than `y`"), no element is more than it. -/
@[spec] theorem slicesMaxFunc_spec [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt) :
    ⦃ s.size ≠ 0 ∧ ∀ x ∈ s.data.toList, ∀ y ∈ s.data.toList, (cmp x y).Returns ⦄ slicesMaxFunc s cmp
    ⦃ fun r => r = selectFirst (fun y m => decide (0 < (GoM.valueD (cmp y m) 0).toInt)) s.data.toList ∧
        (∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = r) ∧
        (IsSWO (fun x y => 0 < (GoM.valueD (cmp x y) 0).toInt) →
          ∀ i : Int, 0 ≤ i ∧ i < s.size → ¬ 0 < (GoM.valueD (cmp (s.at! i.toNat) r) 0).toInt) ⦄ := by
  refine triple_of fun hp => ?_
  obtain ⟨r, hr, heq, h1, h2⟩ := selFunc_spec s cmp (fun c => decide (0 < c)) "slices.MaxFunc: empty list" hp
  exact ⟨r, hr, heq, h1, fun hswo i hi => by simpa using h2 (by simpa using hswo) i hi⟩

/-- `slices.MinFunc`: the result is an element of `s`, and if `c x y < 0` is
a strict weak order, no element is less than it. -/
@[spec] theorem slicesMinFunc_spec [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt) :
    ⦃ s.size ≠ 0 ∧ ∀ x ∈ s.data.toList, ∀ y ∈ s.data.toList, (cmp x y).Returns ⦄ slicesMinFunc s cmp
    ⦃ fun r => r = selectFirst (fun y m => decide ((GoM.valueD (cmp y m) 0).toInt < 0)) s.data.toList ∧
        (∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ s.at! i.toNat = r) ∧
        (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
          ∀ i : Int, 0 ≤ i ∧ i < s.size → ¬ (GoM.valueD (cmp (s.at! i.toNat) r) 0).toInt < 0) ⦄ := by
  refine triple_of fun hp => ?_
  obtain ⟨r, hr, heq, h1, h2⟩ := selFunc_spec s cmp (fun c => decide (c < 0)) "slices.MinFunc: empty list" hp
  exact ⟨r, hr, heq, h1, fun hswo i hi => by simpa using h2 (by simpa using hswo) i hi⟩

/-! ## IsSortedFunc -/

/-- Go's loop of `IsSortedFunc`: `cmp(s[i], s[i-1])` for `i` from `k` down
to 1. -/
def sortedFuncM [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt) : Nat → GoM Bool
  | 0 => pure true
  | k + 1 => do
    let c ← cmp (s.at! (k + 1)) (s.at! k)
    if c.toInt < 0 then pure false else sortedFuncM s cmp k

open Classical in
theorem sortedFuncM_ok [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt)
    (h : ∀ x ∈ s.data.toList, ∀ y ∈ s.data.toList, (cmp x y).Returns) (k : Nat) (hk : k < s.size) :
    sortedFuncM s cmp k = pure (decide (∀ i : Nat, 0 < i → i ≤ k →
      ¬ (GoM.valueD (cmp (s.at! i) (s.at! (i - 1))) 0).toInt < 0)) := by
  induction k with
  | zero =>
    simp only [sortedFuncM]; congr 1; symm; simp only [decide_eq_true_eq]; intro i h1 h2; omega
  | succ k ih =>
    have m1 := at_mem s ((k + 1 : Nat) : Int) ⟨by omega, by omega⟩
    have m2 := at_mem s (k : Int) ⟨by omega, by omega⟩
    simp only [Int.toNat_natCast] at m1 m2
    obtain ⟨c, hc⟩ := h _ m1 _ m2
    have hv : GoM.valueD (cmp (s.at! (k + 1)) (s.at! k)) 0 = c := GoM.valueD_eq_of hc
    simp only [sortedFuncM, hc, bind, Except.bind, pure, Except.pure]
    by_cases hneg : c.toInt < 0
    · simp only [hneg, ↓reduceIte]
      congr 1
      symm; simp only [decide_eq_false_iff_not, Classical.not_forall]
      exact ⟨k + 1, by omega, by omega, by simp [hv, hneg]⟩
    · simp only [hneg, ↓reduceIte]
      rw [ih (by omega)]
      simp only [pure, Except.pure]
      congr 1
      simp only [decide_eq_decide]
      constructor
      · intro hall i hi0 hik
        by_cases e : i = k + 1
        · subst e; simpa [hv] using hneg
        · exact hall i hi0 (by omega)
      · intro hall i hi0 hik; exact hall i hi0 (by omega)

/-- Go `slices.IsSortedFunc(s, cmp)`.
[Go 1.24.11, src/slices/sort.go:53–60](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L53-L60).
Status: assumption (total, effect-free callback). -/
def slicesIsSortedFunc [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt) : GoM Bool :=
  sortedFuncM s cmp (s.size - 1)

/-- `slices.IsSortedFunc`: the result is true if no element is less than the
one before it; and if `c x y < 0` is a strict weak order, if no element is less
than one before it. -/
@[spec] theorem slicesIsSortedFunc_spec [Inhabited α] (s : Slice α) (cmp : α → α → GoM GoInt) :
    ⦃ ∀ x ∈ s.data.toList, ∀ y ∈ s.data.toList, (cmp x y).Returns ⦄ slicesIsSortedFunc s cmp
    ⦃ fun r => (r = true ↔ ∀ i : Int, 0 < i ∧ i < s.size →
          ¬ (GoM.valueD (cmp (s.at! i.toNat) (s.at! (i - 1).toNat)) 0).toInt < 0) ∧
        (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
          (r = true ↔ ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < s.size →
            ¬ (GoM.valueD (cmp (s.at! q.toNat) (s.at! p.toNat)) 0).toInt < 0)) ⦄ := by
  refine triple_of fun hp => ?_
  by_cases hs : s.size = 0
  · refine ⟨true, ?_, ⟨fun _ i hi => by omega, fun _ => rfl⟩, fun _ => ⟨fun _ p q hpq => by omega, fun _ => rfl⟩⟩
    simp only [slicesIsSortedFunc, hs]; rfl
  have hok := sortedFuncM_ok s cmp hp (s.size - 1) (by omega)
  let lt := fun x y => (GoM.valueD (cmp x y) 0).toInt < 0
  have hadj : (∀ i : Nat, 0 < i → i ≤ s.size - 1 → ¬ lt (s.at! i) (s.at! (i - 1))) ↔
      ∀ i : Int, 0 < i ∧ i < s.size → ¬ lt (s.at! i.toNat) (s.at! (i - 1).toNat) := by
    constructor
    · intro h i hi
      have := h i.toNat (by omega) (by omega)
      rwa [show i.toNat - 1 = (i - 1).toNat by omega] at this
    · intro h i hi0 hik
      have := h i ⟨by omega, by omega⟩
      simpa [show ((i : Int) - 1).toNat = i - 1 by omega] using this
  refine ⟨_, hok, ?_, fun hswo => ?_⟩
  · simp only [decide_eq_true_eq]; exact hadj
  · simp only [decide_eq_true_eq]
    refine hadj.trans ⟨fun h p q hpq => ?_, fun h i hi => h (i - 1) i ⟨⟨by omega, by omega⟩, hi.2⟩⟩
    -- induction on the distance `q - p`
    have key : ∀ d : Nat, ∀ q : Int, 0 ≤ q - d → q < s.size →
        ¬ lt (s.at! q.toNat) (s.at! (q - d).toNat) := by
      intro d
      induction d with
      | zero => intro q _ _; rw [show q - ((0 : Nat) : Int) = q by omega]; exact hswo.irrefl _
      | succ d ih =>
        intro q h0 hq
        have h1 := ih q (by omega) hq
        have h2 := h (q - d) ⟨by omega, by omega⟩
        have e : q - (d : Int) - 1 = q - ((d + 1 : Nat) : Int) := by omega
        rw [e] at h2
        exact hswo.2 _ _ _ h2 h1
    have := key (q - p).toNat q (by omega) hpq.2
    rwa [show q - ((q - p).toNat : Int) = p by omega] at this

/-! ## EqualFunc -/

/-- Go's loop of `EqualFunc`: `eq` of the pairs in order, until one is false. -/
def allPairsM (eq : α → β → GoM Bool) : List α → List β → GoM Bool
  | x :: xs, y :: ys => do if (← eq x y) then allPairsM eq xs ys else pure false
  | _, _ => pure true

open Classical in
theorem allPairsM_ok [Inhabited α] [Inhabited β] (eq : α → β → GoM Bool) (xs : List α) (ys : List β)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, (eq x y).Returns) (hl : xs.length = ys.length) :
    allPairsM eq xs ys = pure (decide (∀ i : Nat, i < xs.length → GoM.valueD (eq xs[i]! ys[i]!) false = true)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [allPairsM]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨b, hb⟩ := h x List.mem_cons_self y List.mem_cons_self
      have hv : GoM.valueD (eq x y) false = b := GoM.valueD_eq_of hb
      have ih := ih ys (fun a ha c hc => h a (List.mem_cons_of_mem _ ha) c (List.mem_cons_of_mem _ hc))
        (by simpa using hl)
      simp only [allPairsM, hb, ih, bind, Except.bind, pure, Except.pure]
      cases b with
      | true =>
        simp only [↓reduceIte]
        congr 1
        simp only [decide_eq_decide, List.length_cons]
        constructor
        · intro hall i hi
          cases i with
          | zero => simpa using hv
          | succ i => simpa using hall i (by omega)
        · intro hall i hi; simpa using hall (i + 1) (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        symm; simp only [decide_eq_false_iff_not, Classical.not_forall]
        exact ⟨0, by simp, by simp [hv]⟩

/-- Go `slices.EqualFunc(s1, s2, eq)`.
[Go 1.24.11, src/slices/slices.go:37–48](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L37-L48).
Status: assumption (total, effect-free callback). -/
def slicesEqualFunc (s1 : Slice α) (s2 : Slice β) (eq : α → β → GoM Bool) : GoM Bool :=
  if s1.size = s2.size then allPairsM eq s1.data.toList s2.data.toList else pure false

@[spec] theorem slicesEqualFunc_spec [Inhabited α] [Inhabited β] (s1 : Slice α) (s2 : Slice β)
    (eq : α → β → GoM Bool) :
    ⦃ ∀ x ∈ s1.data.toList, ∀ y ∈ s2.data.toList, (eq x y).Returns ⦄ slicesEqualFunc s1 s2 eq
    ⦃ fun r => r = true ↔ s1.size = s2.size ∧
        ∀ i : Int, 0 ≤ i ∧ i < s1.size → GoM.valueD (eq (s1.at! i.toNat) (s2.at! i.toNat)) false = true ⦄ := by
  refine triple_of fun hp => ?_
  by_cases hs : s1.size = s2.size
  · refine ⟨_, (by simp only [slicesEqualFunc, hs, ↓reduceIte]; exact allPairsM_ok eq _ _ hp (by simpa [Slice.size] using hs)), ?_⟩
    have e1 : ∀ k : Nat, s1.data.toList[k]! = s1.at! k := fun k => by simp [Slice.at!, getElem!_arr]
    have e2 : ∀ k : Nat, s2.data.toList[k]! = s2.at! k := fun k => by simp [Slice.at!, getElem!_arr]
    simp only [decide_eq_true_eq, Array.length_toList, e1, e2]
    constructor
    · intro h; exact ⟨hs, fun i hi => h i.toNat (by simp only [Slice.size] at hi; omega)⟩
    · rintro ⟨_, h⟩ i hi; simpa using h i ⟨by omega, by simp only [Slice.size]; omega⟩
  · exact ⟨false, by simp [slicesEqualFunc, hs]; try rfl, by simp [hs]⟩

/-! ## CompareFunc -/

/-- Go `slices.CompareFunc` on lists, with the values of `cmp`. -/
def compareFuncList (c : α → β → GoInt) : List α → List β → GoInt
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys => if c x y = 0 then compareFuncList c xs ys else c x y

/-- Go's loop of `CompareFunc`. -/
def compareFuncM (cmp : α → β → GoM GoInt) : List α → List β → GoM GoInt
  | [], [] => pure 0
  | [], _ :: _ => pure (-1)
  | _ :: _, [] => pure 1
  | x :: xs, y :: ys => do
    let c ← cmp x y
    if c = 0 then compareFuncM cmp xs ys else pure c

theorem compareFuncM_ok (cmp : α → β → GoM GoInt) (xs : List α) (ys : List β)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, (cmp x y).Returns) :
    compareFuncM cmp xs ys = pure (compareFuncList (fun x y => GoM.valueD (cmp x y) 0) xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨c, hc⟩ := h x List.mem_cons_self y List.mem_cons_self
      have hv : GoM.valueD (cmp x y) 0 = c := GoM.valueD_eq_of hc
      simp only [compareFuncList, hv]
      simp only [compareFuncM, hc, bind, Except.bind, pure, Except.pure]
      split
      · exact ih ys (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      · rfl

theorem compareFuncList_zero [Inhabited α] [Inhabited β] (c : α → β → GoInt) (xs : List α) (ys : List β) :
    compareFuncList c xs ys = 0 ↔ xs.length = ys.length ∧ ∀ i : Nat, i < xs.length → c xs[i]! ys[i]! = 0 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compareFuncList] <;> decide
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareFuncList]; try decide
    | cons y ys =>
      simp only [compareFuncList, List.length_cons, Nat.add_right_cancel_iff]
      split
      · rename_i hxy
        rw [ih ys]
        constructor
        · rintro ⟨hl, hall⟩; refine ⟨hl, fun i hi => ?_⟩
          cases i with
          | zero => simpa using hxy
          | succ i => simpa using hall i (by omega)
        · rintro ⟨hl, hall⟩; exact ⟨hl, fun i hi => by simpa using hall (i + 1) (by omega)⟩
      · rename_i hxy
        constructor
        · intro e; exact absurd e hxy
        · rintro ⟨_, hall⟩; exact absurd (by simpa using hall 0 (by omega)) hxy

/-- Go `slices.CompareFunc(s1, s2, cmp)`.
[Go 1.24.11, src/slices/slices.go:78–92](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L78-L92).
Status: assumption (total, effect-free callback). -/
def slicesCompareFunc (s1 : Slice α) (s2 : Slice β) (cmp : α → β → GoM GoInt) : GoM GoInt :=
  compareFuncM cmp s1.data.toList s2.data.toList

/-- `slices.CompareFunc`: the result is `compareFuncList` of the values of
`cmp`. It is 0 if the lengths are equal and each `cmp` is 0; and it is from
-1 to 1 if each `cmp` is. -/
@[spec] theorem slicesCompareFunc_spec [Inhabited α] [Inhabited β] (s1 : Slice α) (s2 : Slice β)
    (cmp : α → β → GoM GoInt) :
    ⦃ ∀ x ∈ s1.data.toList, ∀ y ∈ s2.data.toList, (cmp x y).Returns ⦄ slicesCompareFunc s1 s2 cmp
    ⦃ fun r => r = compareFuncList (fun x y => GoM.valueD (cmp x y) 0) s1.data.toList s2.data.toList ∧
        (r.toInt = 0 ↔ s1.size = s2.size ∧
          ∀ i : Int, 0 ≤ i ∧ i < s1.size → (GoM.valueD (cmp (s1.at! i.toNat) (s2.at! i.toNat)) 0).toInt = 0) ∧
        ((∀ x ∈ s1.data.toList, ∀ y ∈ s2.data.toList,
            -1 ≤ (GoM.valueD (cmp x y) 0).toInt ∧ (GoM.valueD (cmp x y) 0).toInt ≤ 1) →
          -1 ≤ r.toInt ∧ r.toInt ≤ 1) ⦄ := by
  refine triple_of fun hp => ?_
  refine ⟨_, compareFuncM_ok cmp _ _ hp, rfl, ?_, fun hr => ?_⟩
  · have e1 : ∀ k : Nat, s1.data.toList[k]! = s1.at! k := fun k => by simp [Slice.at!, getElem!_arr]
    have e2 : ∀ k : Nat, s2.data.toList[k]! = s2.at! k := fun k => by simp [Slice.at!, getElem!_arr]
    have z : ∀ v : GoInt, v.toInt = 0 ↔ v = 0 := fun v =>
      ⟨fun h => Int64.toInt_inj.1 (by rw [h]; rfl), fun h => by rw [h]; rfl⟩
    rw [z, compareFuncList_zero]
    simp only [e1, e2, z, Array.length_toList]
    constructor
    · rintro ⟨hl, hall⟩; exact ⟨hl, fun i hi => hall i.toNat (by simp only [Slice.size] at hi; omega)⟩
    · rintro ⟨hl, hall⟩; exact ⟨hl, fun i hi => by simpa using hall i ⟨by omega, by simp only [Slice.size]; omega⟩⟩
  · -- the values of `cmp` that the result can be are values on elements of the slices
    have key : ∀ (xs : List α) (ys : List β), (∀ x ∈ xs, ∀ y ∈ ys,
        -1 ≤ (GoM.valueD (cmp x y) 0).toInt ∧ (GoM.valueD (cmp x y) 0).toInt ≤ 1) →
        -1 ≤ (compareFuncList (fun x y => GoM.valueD (cmp x y) 0) xs ys).toInt ∧
          (compareFuncList (fun x y => GoM.valueD (cmp x y) 0) xs ys).toInt ≤ 1 := by
      intro xs
      induction xs with
      | nil => intro ys _; cases ys <;> simp [compareFuncList] <;> decide
      | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => simp [compareFuncList]; try decide
        | cons y ys =>
          simp only [compareFuncList]
          split
          · exact ih ys (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
          · exact h x List.mem_cons_self y List.mem_cons_self
    exact key _ _ hr

/-! ## CompactFunc -/

/-- Go `slices.CompactFunc` on the elements after `p`: `y` is kept if
`eq(y, p)` is false, where `p` is the element before `y`. -/
def compactFuncList (e : α → α → Bool) : α → List α → List α
  | _, [] => []
  | p, y :: ys => if e y p then compactFuncList e y ys else y :: compactFuncList e y ys

/-- Go's loop of `CompactFunc`: `eq(s[k], s[k-1])` for each `k` from 1, in order. -/
def compactFuncM (eq : α → α → GoM Bool) : α → List α → GoM (List α)
  | _, [] => pure []
  | p, y :: ys => do
    let b ← eq y p
    let r ← compactFuncM eq y ys
    pure (if b then r else y :: r)

theorem compactFuncM_ok (eq : α → α → GoM Bool) (S : List α) (hS : ∀ x ∈ S, ∀ y ∈ S, (eq x y).Returns)
    (l : List α) (hl : ∀ y ∈ l, y ∈ S) (p : α) (hp : p ∈ S) :
    compactFuncM eq p l = pure (compactFuncList (fun x y => GoM.valueD (eq x y) false) p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨b, hb⟩ := hS y (hl y List.mem_cons_self) p hp
    have hv : GoM.valueD (eq y p) false = b := GoM.valueD_eq_of hb
    simp only [compactFuncM, compactFuncList, hb, bind, Except.bind,
      ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y (hl y List.mem_cons_self)]
    try (cases b <;> rfl)

theorem compactFuncList_sub (e : α → α → Bool) (p : α) (l : List α) :
    (compactFuncList e p l).Sublist l := by
  induction l generalizing p with
  | nil => exact List.Sublist.slnil
  | cons y ys ih =>
    simp only [compactFuncList]
    split
    · exact (ih y).cons y
    · exact (ih y).cons_cons y

/-- The elements of `compactFuncList` are those where `e` with the element
before is false. -/
theorem compactFuncList_keep (e : α → α → Bool) (p : α) (l : List α) (i : Nat) (hi : i < l.length)
    (he : e l[i] ((p :: l)[i]'(by simp; omega)) = false) : l[i] ∈ compactFuncList e p l := by
  induction l generalizing p i with
  | nil => simp at hi
  | cons y ys ih =>
    simp only [compactFuncList]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at he ⊢
      simp [he]
    | succ i =>
      simp only [List.getElem_cons_succ] at he ⊢
      have := ih y i (by simp at hi; omega) he
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

/-- Go `slices.CompactFunc(s, eq)`: the first element, and each element
where `eq` with the element before it is false. Go writes the result into
`s` and gives `s[:k]`, so the translator treats it as `slices.Delete`: the
result replaces `s`.
[Go 1.24.11, src/slices/slices.go:387–406](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L387-L406).
Status: assumption (total, effect-free callback). -/
def slicesCompactFunc (s : Slice α) (eq : α → α → GoM Bool) : GoM (Slice α) :=
  match s.data.toList with
  | [] => pure s
  | x :: xs => do
    let l ← compactFuncM eq x xs
    if h : (x :: l).length < 2 ^ 63 then pure ⟨(x :: l).toArray, by simpa using h⟩
    else throw (.panic "slice too long")

@[spec] theorem slicesCompactFunc_spec [Inhabited α] (s : Slice α) (eq : α → α → GoM Bool) :
    ⦃ ∀ x ∈ s.data.toList, ∀ y ∈ s.data.toList, (eq x y).Returns ⦄ slicesCompactFunc s eq
    ⦃ fun r => (r.data.toList = match s.data.toList with
        | [] => []
        | x :: xs => x :: compactFuncList (fun a b => GoM.valueD (eq a b) false) x xs) ∧
        r.data.toList.Sublist s.data.toList ∧ r.size ≤ s.size ∧
        (∀ v, v ∈ r.data.toList → v ∈ s.data.toList) ∧
        (s.size ≠ 0 → r.size ≠ 0 ∧ r.at! 0 = s.at! 0) ∧
        (∀ i : Int, 0 < i ∧ i < s.size →
          GoM.valueD (eq (s.at! i.toNat) (s.at! (i - 1).toNat)) false = false →
          ∃ j : Int, (0 ≤ j ∧ j < r.size) ∧ r.at! j.toNat = s.at! i.toNat) ⦄ := by
  refine triple_of fun hp => ?_
  have hm := fun v => mem_iff_at s v
  unfold slicesCompactFunc
  split
  · rename_i h
    refine ⟨s, rfl, by rw [h], List.Sublist.refl _, Nat.le_refl _, fun v hv => hv, fun hs => ⟨hs, rfl⟩, fun i hi => ?_⟩
    have : s.size = 0 := by simpa [Slice.size] using congrArg List.length h
    omega
  · rename_i x xs h
    let e := fun a b => GoM.valueD (eq a b) false
    have hS : ∀ y ∈ xs, y ∈ s.data.toList := fun y hy => by rw [h]; exact List.mem_cons_of_mem _ hy
    have hx : x ∈ s.data.toList := by rw [h]; exact List.mem_cons_self
    have hsub : (x :: compactFuncList e x xs).Sublist s.data.toList := by
      rw [h]; exact (compactFuncList_sub e x xs).cons_cons x
    have hlen : (x :: compactFuncList e x xs).length < 2 ^ 63 :=
      Nat.lt_of_le_of_lt hsub.length_le (by simpa using s.size_lt)
    refine ⟨⟨(x :: compactFuncList e x xs).toArray, by simpa using hlen⟩, ?_, ?_⟩
    · simp only [compactFuncM_ok eq _ hp xs hS x hx, bind, Except.bind, pure, Except.pure]
      split
      · rfl
      · rename_i hn; exact absurd hlen hn
    have hsz : s.size = xs.length + 1 := by simpa [Slice.size] using congrArg List.length h
    have rd : ∀ k : Nat, s.at! k = (x :: xs)[k]! := fun k => by
      simp only [Slice.at!, getElem!_arr]; rw [h]; simp
    refine ⟨?_, by simpa using hsub, ?_, fun v hv => hsub.subset (by simpa using hv),
      fun _ => ⟨by simp [Slice.size], ?_⟩, fun i hi hne => ?_⟩
    · simp [e]
    · simpa [Slice.size_eq] using hsub.length_le
    · simp [Slice.at!, rd]
    · obtain ⟨j, hj⟩ : ∃ j, i.toNat = j + 1 := ⟨i.toNat - 1, by omega⟩
      have hj' : (i - 1).toNat = j := by omega
      have hjl : j < xs.length := by omega
      rw [hj, hj'] at hne
      have h1 : s.at! (j + 1) = xs[j] := by rw [rd]; simp [hjl]
      have h2 : s.at! j = (x :: xs)[j]'(by simp; omega) := by
        rw [rd]; exact getElem!_pos (x :: xs) j (by simp; omega)
      have hmem : xs[j] ∈ compactFuncList e x xs :=
        compactFuncList_keep e x xs j hjl (by simpa [e, h1, h2] using hne)
      rw [hj]
      exact (mem_iff_at (⟨(x :: compactFuncList e x xs).toArray, by simpa using hlen⟩ : Slice α) _).1
        (by rw [h1]; simp [hmem])

/-! ## BinarySearchFunc -/

/-- Go `slices.BinarySearchFunc(s, t, cmp)`: the loop of `sort.Search` with
`cmp(s[h], t) >= 0`, and whether `cmp` of the element there is 0.
[Go 1.24.11, src/slices/sort.go:152–168](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L152-L168).
Status: assumption (total, effect-free callback). -/
def slicesBinarySearchFunc [Inhabited α] (s : Slice α) (t : β) (cmp : α → β → GoM GoInt) :
    GoM (GoInt × Bool) := do
  let i ← sortSearch s.len (fun h => do
    let c ← cmp (s.at! h.toInt.toNat) t
    pure (decide (0 ≤ c.toInt)))
  if i.toInt < s.size then do
    let c ← cmp (s.at! i.toInt.toNat) t
    pure (i, decide (c.toInt = 0))
  else pure (i, false)

/-- `slices.BinarySearchFunc`: the index is from 0 to the length; the flag
says if `cmp` there is 0; and if the elements where `cmp` is less than 0 are
first, the elements before the index are those. For any total callback,
the sortSearch equation fixes the exact index even without monotonicity. -/
@[spec] theorem slicesBinarySearchFunc_spec [Inhabited α] (s : Slice α) (t : β) (cmp : α → β → GoM GoInt) :
    ⦃ ∀ x ∈ s.data.toList, (cmp x t).Returns ⦄ slicesBinarySearchFunc s t cmp
    ⦃ fun r => (0 ≤ r.1.toInt ∧ r.1.toInt ≤ (s.size : Int)) ∧
        sortSearch s.len (fun h => do
          let c ← cmp (s.at! h.toInt.toNat) t
          pure (decide (0 ≤ c.toInt))) = pure r.1 ∧
        (r.2 = true ↔ r.1.toInt < (s.size : Int) ∧ (GoM.valueD (cmp (s.at! r.1.toInt.toNat) t) 0).toInt = 0) ∧
        ((∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < s.size →
            ¬ (GoM.valueD (cmp (s.at! p.toNat) t) 0).toInt < 0 →
            ¬ (GoM.valueD (cmp (s.at! q.toNat) t) 0).toInt < 0) →
          (∀ k : Int, 0 ≤ k ∧ k < r.1.toInt → (GoM.valueD (cmp (s.at! k.toNat) t) 0).toInt < 0) ∧
          (∀ k : Int, r.1.toInt ≤ k ∧ k < (s.size : Int) →
            ¬ (GoM.valueD (cmp (s.at! k.toNat) t) 0).toInt < 0)) ⦄ := by
  refine triple_of fun hp => ?_
  have hsz := s.size_lt
  have hlen : s.len.toInt = s.size := by
    simp only [Slice.len]; exact toInt_ofNat_lt _ (by simpa [Slice.size] using hsz)
  let f : GoInt → GoM Bool := fun h => do
    let c ← cmp (s.at! h.toInt.toNat) t
    pure (decide (0 ≤ c.toInt))
  have hof : ∀ k : Int, 0 ≤ k → k < s.size → (Int64.ofInt k).toInt = k := fun k h0 h1 =>
    Int64.toInt_ofInt_of_le (by omega) (by simp only [Slice.size] at *; omega)
  have hfv : ∀ k : Int, 0 ≤ k → k < s.size →
      GoM.valueD (f (Int64.ofInt k)) false = decide (0 ≤ (GoM.valueD (cmp (s.at! k.toNat) t) 0).toInt) := by
    intro k h0 h1
    obtain ⟨c, hc⟩ := hp _ (at_mem s k ⟨h0, h1⟩)
    simp only [f, hof k h0 h1, hc, bind, Except.bind]; rfl
  have hret : ∀ k : Int, 0 ≤ k → k < s.len.toInt → (f (Int64.ofInt k)).Returns := by
    intro k h0 h1
    rw [hlen] at h1
    obtain ⟨c, hc⟩ := hp _ (at_mem s k ⟨h0, h1⟩)
    exact ⟨_, by simp only [f, hof k h0 h1, hc, bind, Except.bind]; rfl⟩
  obtain ⟨i, hi, h1, h2, _, h4⟩ := GoM.ok_of_triple (sortSearch_spec s.len f) hret
  rw [hlen] at h2 h4
  have hile : i.toInt ≤ s.size := h2 (by omega)
  have hmonoPart : (∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < s.size →
      ¬ (GoM.valueD (cmp (s.at! p.toNat) t) 0).toInt < 0 →
      ¬ (GoM.valueD (cmp (s.at! q.toNat) t) 0).toInt < 0) →
      (∀ k : Int, 0 ≤ k ∧ k < i.toInt → (GoM.valueD (cmp (s.at! k.toNat) t) 0).toInt < 0) ∧
      (∀ k : Int, i.toInt ≤ k ∧ k < (s.size : Int) → ¬ (GoM.valueD (cmp (s.at! k.toNat) t) 0).toInt < 0) := by
    intro hmono
    have hm' : ∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < s.size →
        GoM.valueD (f (Int64.ofInt k1)) false = true → GoM.valueD (f (Int64.ofInt k2)) false = true := by
      intro k1 k2 h0 h12 h2'
      rw [hfv k1 h0 (by omega), hfv k2 (by omega) h2']
      simp only [decide_eq_true_eq]
      intro a; have := hmono k1 k2 ⟨⟨h0, h12⟩, h2'⟩ (by omega); omega
    obtain ⟨h5, h6⟩ := h4 hm'
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h5 k hk.1 hk.2
      rw [hfv k hk.1 (by omega)] at this
      simpa using this
    · have hi0 := h6 (by omega)
      rw [hfv i.toInt h1 (by omega)] at hi0
      simp only [decide_eq_true_eq] at hi0
      have := hmono i.toInt k ⟨⟨h1, hk.1⟩, hk.2⟩ (by omega)
      simpa using this
  by_cases hin : i.toInt < s.size
  · obtain ⟨c, hc⟩ := hp _ (at_mem s i.toInt ⟨h1, hin⟩)
    have hv : GoM.valueD (cmp (s.at! i.toInt.toNat) t) 0 = c := GoM.valueD_eq_of hc
    refine ⟨(i, decide (c.toInt = 0)), ?_, ⟨h1, hile⟩, hi, ?_, hmonoPart⟩
    · simp only [slicesBinarySearchFunc]
      show (do let i ← sortSearch s.len f; _) = _
      simp only [hi, hin, hc, bind, Except.bind, ↓reduceIte, pure, Except.pure]
    · simp only [hv, hin, decide_eq_true_eq, true_and]
  · refine ⟨(i, false), ?_, ⟨h1, hile⟩, hi, by simp [hin], hmonoPart⟩
    simp only [slicesBinarySearchFunc]
    show (do let i ← sortSearch s.len f; _) = _
    simp only [hi, hin, bind, Except.bind, ↓reduceIte]; try rfl

/-! ## sort.SliceIsSorted -/

/-- A `less` function as a comparison: -1 if `less(x, y)`, else 0. It calls
`less` once, so `IsSortedFunc` with it calls `less` as Go's
`sort.SliceIsSorted` does. -/
def ltCmp (lt : α → α → GoM Bool) (x y : α) : GoM GoInt := do
  let b ← lt x y
  pure (if b then -1 else 0)

theorem ltCmp_valueD (lt : α → α → GoM Bool) (x y : α) :
    (GoM.valueD (ltCmp lt x y) 0).toInt < 0 ↔ ltb lt x y = true := by
  unfold ltCmp ltb
  cases h : lt x y with
  | error e => simp [bind, Except.bind, GoM.valueD]; try decide
  | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure, GoM.valueD] <;> decide

theorem ltCmp_returns (lt : α → α → GoM Bool) (x y : α) (h : (lt x y).Returns) : (ltCmp lt x y).Returns := by
  obtain ⟨b, hb⟩ := h
  exact ⟨_, by simp only [ltCmp, hb, bind, Except.bind]; rfl⟩

/-- Go `sort.SliceIsSorted(a, less)`: `less(a[i], a[i-1])` for `i` from the
end, as `slices.IsSortedFunc`. The translator permits a `less` that reads
the slice only as `a[i]` and `a[j]`, as for `sort.Slice`.
[Go 1.24.11, src/sort/slice.go:52–61](https://github.com/golang/go/blob/go1.24.11/src/sort/slice.go#L52-L61).
Also models `sort.IsSorted` in [Go 1.24.11, src/sort/sort.go:108–116](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L108-L116).
Status: assumption (total, effect-free callback). -/
def sortSliceIsSorted [Inhabited α] (a : Slice α) (lt : α → α → GoM Bool) : GoM Bool :=
  slicesIsSortedFunc a (ltCmp lt)

@[spec] theorem sortSliceIsSorted_spec [Inhabited α] (a : Slice α) (lt : α → α → GoM Bool) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (lt x y).Returns ⦄ sortSliceIsSorted a lt
    ⦃ fun r => (r = true ↔ ∀ i : Int, 0 < i ∧ i < a.size → ltb lt (a.at! i.toNat) (a.at! (i - 1).toNat) = false) ∧
        (IsSWO (fun x y => ltb lt x y = true) →
          (r = true ↔ ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < a.size → ltb lt (a.at! q.toNat) (a.at! p.toNat) = false)) ⦄ := by
  refine triple_of fun hp => ?_
  obtain ⟨r, hr, h1, h2⟩ := GoM.ok_of_triple (slicesIsSortedFunc_spec a (ltCmp lt))
    (fun x hx y hy => ltCmp_returns lt x y (hp x hx y hy))
  refine ⟨r, hr, ?_, fun hswo => ?_⟩
  · simpa only [ltCmp_valueD, Bool.not_eq_true] using h1
  · have := h2 (by simpa only [ltCmp_valueD] using hswo)
    simpa only [ltCmp_valueD, Bool.not_eq_true] using this

/-! ## sort.Reverse -/

/-- The less function of `sort.Reverse(data)`: `data.Less(j, i)`. The
translator uses it in `sort.Sort`, `sort.Stable` and `sort.IsSorted`.
[Go 1.24.11, src/sort/sort.go:95–97](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L95-L97).
See `sort.Reverse` in [Go 1.24.11, src/sort/sort.go:100–102](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L100-L102).
Status: exact argument reversal. -/
def revLess (lt : α → α → GoM Bool) (x y : α) : GoM Bool := lt y x

@[simp, go_simp] theorem revLess_eq (lt : α → α → GoM Bool) (x y : α) : revLess lt x y = lt y x := rfl

/-- The order of `sort.IntSlice` and `sort.StringSlice` and its reverse. -/
@[simp, go_simp] theorem isSWO_lt [GoOrdered β] : IsSWO (fun x y : β => x < y) := isSWO_ordered id

@[simp, go_simp] theorem isSWO_gt [GoOrdered β] : IsSWO (fun x y : β => y < x) := isSWO_ordered_flip id

/-! ## sort.Find -/

/-- Go `sort.Find(n, cmp)`: the loop of `sort.Search` with `cmp(h) <= 0`,
and whether `cmp` of the index is 0.
[Go 1.24.11, src/sort/search.go:99–115](https://github.com/golang/go/blob/go1.24.11/src/sort/search.go#L99-L115).
Status: assumption (total, effect-free callback). -/
def sortFind (n : GoInt) (cmp : GoInt → GoM GoInt) : GoM (GoInt × Bool) := do
  let i ← sortSearch n (fun h => do
    let c ← cmp h
    pure (decide (c.toInt ≤ 0)))
  if i.toInt < n.toInt then do
    let c ← cmp i
    pure (i, decide (c.toInt = 0))
  else pure (i, false)

/-- `sort.Find`: the index is from 0 to `n`; the flag says if `cmp` there is
0; and if `cmp` is more than 0 and then not, the index is the first where it
is not more than 0. The sortSearch equation also specifies the midpoint
decisions without a monotonicity hypothesis. -/
@[spec] theorem sortFind_spec (n : GoInt) (cmp : GoInt → GoM GoInt) :
    ⦃ ∀ k : Int, 0 ≤ k → k < n.toInt → (cmp (Int64.ofInt k)).Returns ⦄ sortFind n cmp
    ⦃ fun r => 0 ≤ r.1.toInt ∧ (0 ≤ n.toInt → r.1.toInt ≤ n.toInt) ∧
        ((n.toInt ≤ 0 → r.1.toInt = 0) ∧
          sortSearch n (fun h => do
            let c ← cmp h
            pure (decide (c.toInt ≤ 0))) = pure r.1) ∧
        (r.2 = true ↔ r.1.toInt < n.toInt ∧ (GoM.valueD (cmp r.1) 0).toInt = 0) ∧
        ((∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < n.toInt →
            (GoM.valueD (cmp (Int64.ofInt k1)) 0).toInt ≤ 0 → (GoM.valueD (cmp (Int64.ofInt k2)) 0).toInt ≤ 0) →
          (∀ k : Int, 0 ≤ k → k < r.1.toInt → 0 < (GoM.valueD (cmp (Int64.ofInt k)) 0).toInt) ∧
          (r.1.toInt < n.toInt → (GoM.valueD (cmp r.1) 0).toInt ≤ 0)) ⦄ := by
  refine triple_of fun hp => ?_
  let f : GoInt → GoM Bool := fun h => do
    let c ← cmp h
    pure (decide (c.toInt ≤ 0))
  have hfv : ∀ k : Int, 0 ≤ k → k < n.toInt →
      GoM.valueD (f (Int64.ofInt k)) false = decide ((GoM.valueD (cmp (Int64.ofInt k)) 0).toInt ≤ 0) := by
    intro k h0 h1
    obtain ⟨c, hc⟩ := hp k h0 h1
    simp only [f, hc, bind, Except.bind]; rfl
  have hret : ∀ k : Int, 0 ≤ k → k < n.toInt → (f (Int64.ofInt k)).Returns := by
    intro k h0 h1
    obtain ⟨c, hc⟩ := hp k h0 h1
    exact ⟨_, by simp only [f, hc, bind, Except.bind]; rfl⟩
  obtain ⟨i, hi, h1, h2, h3, h4⟩ := GoM.ok_of_triple (sortSearch_spec n f) hret
  have hn1 := n.toInt_lt
  have hn2 := n.le_toInt
  have hii : ∀ k : Int, 0 ≤ k → k < n.toInt → Int64.ofInt k = i → k = i.toInt := by
    intro k h0 h1 e; rw [← e]; exact (Int64.toInt_ofInt_of_le (by omega) (by omega)).symm
  have hmonoPart : (∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < n.toInt →
      (GoM.valueD (cmp (Int64.ofInt k1)) 0).toInt ≤ 0 → (GoM.valueD (cmp (Int64.ofInt k2)) 0).toInt ≤ 0) →
      (∀ k : Int, 0 ≤ k → k < i.toInt → 0 < (GoM.valueD (cmp (Int64.ofInt k)) 0).toInt) ∧
      (i.toInt < n.toInt → (GoM.valueD (cmp i) 0).toInt ≤ 0) := by
    intro hmono
    have hm' : ∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < n.toInt →
        GoM.valueD (f (Int64.ofInt k1)) false = true → GoM.valueD (f (Int64.ofInt k2)) false = true := by
      intro k1 k2 h0 h12 h2'
      rw [hfv k1 h0 (by omega), hfv k2 (by omega) h2']
      simp only [decide_eq_true_eq]
      exact hmono k1 k2 h0 h12 h2'
    obtain ⟨h5, h6⟩ := h4 hm'
    refine ⟨fun k hk0 hk1 => ?_, fun hin => ?_⟩
    · have := h5 k hk0 hk1
      rw [hfv k hk0 (by have := h2 (by omega); omega)] at this
      simp only [decide_eq_false_iff_not] at this
      omega
    · have := h6 hin
      rw [hfv i.toInt h1 hin, Int64.ofInt_toInt] at this
      simpa using this
  by_cases hin : i.toInt < n.toInt
  · obtain ⟨c, hc⟩ := hp i.toInt h1 hin
    rw [Int64.ofInt_toInt] at hc
    have hv : GoM.valueD (cmp i) 0 = c := GoM.valueD_eq_of hc
    refine ⟨(i, decide (c.toInt = 0)), ?_, h1, h2, ⟨h3, hi⟩, ?_, hmonoPart⟩
    · simp only [sortFind]
      show (do let i ← sortSearch n f; _) = _
      simp only [hi, hin, hc, bind, Except.bind, ↓reduceIte, pure, Except.pure]
    · simp only [hv, hin, decide_eq_true_eq, true_and]
  · refine ⟨(i, false), ?_, h1, h2, ⟨h3, hi⟩, by simp [hin], hmonoPart⟩
    simp only [sortFind]
    show (do let i ← sortSearch n f; _) = _
    simp only [hi, hin, bind, Except.bind, ↓reduceIte]; try rfl

end Std
end Go2Lean
