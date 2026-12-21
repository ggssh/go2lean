/-
Models of the Go library functions that take a function value (issue #45).

A Go function value `func(A) B` is a Lean function `A → GoM B`: the call can
panic. A call that returns a value is `GoM.Returns`. A contract that calls a
function parameter `f(x)` reads `GoM.valueD (f x) d`, the value that the call
returns (or the zero value `d` if it panics).

Each model has a proved spec, with the facts about the function value as
hypotheses: that each call returns a value (`GoM.Returns`), and for a sort
that the order is a strict weak order (`Std.IsSWO`). The differential test
(`go2lean run-diff`) compares each model with Go.

| Go | Model |
|---|---|
| `sort.Slice(a, less)` | `Std.sortSlice` (in-out) |
| `sort.SliceStable(a, less)` | `Std.sortSliceStable` (in-out) |
| `slices.SortFunc(a, cmp)` | `Std.slicesSortFunc` (in-out) |
| `slices.SortStableFunc(a, cmp)` | `Std.slicesSortStableFunc` (in-out) |
| `sort.Search(n, f)` | `Std.sortSearch` |
| `slices.IndexFunc(s, f)` | `Std.slicesIndexFunc` |
| `slices.ContainsFunc(s, f)` | `Std.slicesContainsFunc` |
| `slices.DeleteFunc(s, del)` | `Std.slicesDeleteFunc` |

`sort.Slice` calls `less(i, j)` with two indexes, and `less` reads the slice
that is sorted. The translator permits only a `less` that reads its slice as
`a[i]` and `a[j]`, and nothing else of `i` and `j`. Then `less` is a function
of the two elements, and the model takes `α → α → GoM Bool`.

A sort that is not stable (`sort.Slice`, `slices.SortFunc`) can put equal
elements in any order. Its result is opaque, with a proved permutation
and ordering guarantee. The compiled witness agrees with Go's insertion
sort on at most 12 elements under a strict weak order. Larger inputs and
invalid orders are marked as unknown when executing the witness.
For either kind of sort, a failed all-pairs check leaves it unknown whether
Go encounters the failing comparison at all (#668).
-/
import Go2Lean.Slices
import Go2Lean.Errors

open Std.WP

set_option linter.unusedVariables false

namespace Go2Lean

/-- The call returns a value: it does not panic. -/
def GoM.Returns {β : Type} (x : GoM β) : Prop := ∃ v, x = pure v

@[simp, go_simp] theorem GoM.returns_pure {β : Type} (v : β) : (pure v : GoM β).Returns := ⟨v, rfl⟩

@[simp, go_simp] theorem GoM.returns_throw {β : Type} (e : GoError) : ¬ (throw e : GoM β).Returns := by
  rintro ⟨v, h⟩
  cases h

/-- `vcgen` uses this for each call of a function parameter `f`: the call
returns the value that the contract reads as `f(x)`. The proof stub of a
function with function parameters has it (`go_fn_spec`). -/
theorem GoM.triple_returns {β : Type} (x : GoM β) : ⦃ x.Returns ⦄ x ⦃ fun r => x = pure r ⦄ :=
  Std.triple_of (fun ⟨v, h⟩ => ⟨v, h, h⟩)

/-- Each function meets the contract `//lean:may_panic` with no other
clause: for example a function that calls function values that can be nil
(issue #135). -/
theorem GoM.triple_true {α : Type} (x : GoM α) : ⦃ True ⦄ x ⦃ fun _ => True; fun _ => True ⦄ := by
  cases x with
  | ok a => exact (by vcgen : ⦃ True ⦄ (pure a : GoM α) ⦃ fun _ => True; fun _ => True ⦄)
  | error e => exact (by vcgen : ⦃ True ⦄ (throw e : GoM α) ⦃ fun _ => True; fun _ => True ⦄)

/-- The name of the hypothesis of a function parameter, for a proof by hand. -/
theorem GoM.valueD_eq_of {β : Type} {x : GoM β} {v d : β} (h : x = pure v) :
    GoM.valueD x d = v := by
  subst h; rfl

attribute [go_simp] Int8.ofInt_toInt Int16.ofInt_toInt Int32.ofInt_toInt Int64.ofInt_toInt

open Lean Elab Tactic Meta in
/-- `go_fn_inst` is for a proof about a function that has function
parameters, or struct parameters with fields of a function type. A
contract such as `forall y int :: returns(f(y))` says
`∀ y : Int, (f (Int64.ofInt y)).Returns`. For each hypothesis `∀ y : Int, …`,
and each integer term `a` that is the argument of a function in a hypothesis or
the goal, it adds the instance at `a.toInt`. Then `go_norm` reduces
`Int64.ofInt a.toInt` to `a`. -/
elab "go_fn_inst" : tactic => do
  let intTypes := [``Int8, ``Int16, ``Int32, ``Int64]
  let args ← withMainContext do
    let mut out : Array (Expr × Name) := #[]
    let mut stack : Array Expr := #[← instantiateMVars (← getMainTarget)]
    for d in (← getLCtx) do
      if !d.isImplementationDetail then stack := stack.push (← instantiateMVars d.type)
    while h : stack.size > 0 do
      let e := stack.back
      stack := stack.pop
      let env ← getEnv
      -- A function value is an `Option` of a function, and its call is
      -- `GoFunc.callN F a₁ … aₙ` (issue #241): the arguments are the `aᵢ`.
      if let .const cn _ := e.getAppFn then
        let callN := [``GoFunc.call1, ``GoFunc.call2, ``GoFunc.call3, ``GoFunc.call4].findIdx? (· == cn)
        if let some k := callN then
          let n := k + 1
          let args := e.getAppArgs
          if args.size == 2 * n + 2 then
            let fnTerm := args[n + 1]!
            let fieldFn := match fnTerm.getAppFn with
              | .const pn _ => env.isProjectionFn pn && fnTerm.getAppArgs.any (·.getAppFn.isFVar)
              | _ => false
            if fnTerm.getAppFn.isFVar || fieldFn then
              for i in [n + 2:args.size] do
                let a := args[i]!
                if !a.hasLooseBVars && !a.hasMVar then
                  if let .const tn [] := (← whnfR (← inferType a)).getAppFn then
                    if tn ∈ intTypes && !out.any (·.1 == a) then out := out.push (a, tn)
      -- The function of a library call: `GoFunc.get F a₁ …`.
      if let .const cn _ := e.getAppFn then
        if cn == ``GoFunc.get && e.getAppNumArgs ≥ 4 then
          let args := e.getAppArgs
          let fnTerm := args[2]!
          let fieldFn := match fnTerm.getAppFn with
            | .const pn _ => env.isProjectionFn pn && fnTerm.getAppArgs.any (·.getAppFn.isFVar)
            | _ => false
          if fnTerm.getAppFn.isFVar || fieldFn then
            for i in [3:args.size] do
              let a := args[i]!
              if !a.hasLooseBVars && !a.hasMVar then
                if let .const tn [] := (← whnfR (← inferType a)).getAppFn then
                  if tn ∈ intTypes && !out.any (·.1 == a) then out := out.push (a, tn)
      if let .app f a := e then
        -- A function parameter `f a`, or a field of a function type of a
        -- struct parameter `o.f a` (issue #91).
        let fieldFn := match f.getAppFn with
          | .const n _ => env.isProjectionFn n && f.getAppArgs.any (·.getAppFn.isFVar)
          | _ => false
        if (f.getAppFn.isFVar || fieldFn) && !a.hasLooseBVars && !a.hasMVar then
          if let .const n [] := (← whnfR (← inferType a)).getAppFn then
            if n ∈ intTypes && !out.any (·.1 == a) then out := out.push (a, n)
        stack := stack.push f |>.push a
      else
        match e with
        | .lam _ t b _ => stack := stack.push t |>.push b
        | .forallE _ t b _ => stack := stack.push t |>.push b
        | .mdata _ b => stack := stack.push b
        | _ => pure ()
    return out
  let foralls ← withMainContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      match ← instantiateMVars d.type with
      | .forallE _ (.const ``Int []) b _ =>
        -- Only a hypothesis that uses an `ofInt` of the variable.
        if b.find? (fun e => e.isApp && e.getAppFn.isConst &&
            (e.getAppFn.constName!.toString.endsWith ".ofInt")) |>.isSome then
          return acc.push d.fvarId
        return acc
      | _ => return acc
  for h in foralls do
    for (a, n) in args do
      liftMetaTactic fun g => g.withContext do
        let pf := mkApp (mkFVar h) (mkApp (mkConst (n ++ `toInt)) a)
        let (_, g') ← (← g.assert `hfn (← inferType pf) pf).intro1P
        return [g']

open Lean Elab Tactic Meta in
/-- `go_subst_toInt` replaces a variable `x : Int64` with `y` where a hypothesis
says `x.toInt = y.toInt`. `go_norm` makes such hypotheses from `x = y`. The
variable of a call result then has the value that the call gives, and a fact
about `f x` for a function parameter `f` applies. -/
elab "go_subst_toInt" : tactic => do
  let hs ← withMainContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      match (← instantiateMVars d.type).eq? with
      | some (_, l, r) =>
        if l.isAppOfArity ``Int64.toInt 1 && r.isAppOfArity ``Int64.toInt 1 && l.appArg!.isFVar then
          return acc.push d.fvarId
        return acc
      | none => return acc
  for h in hs do
    try
      let hs ← withMainContext <| Term.exprToSyntax (mkFVar h)
      evalTactic (← `(tactic| (have e := Int64.toInt_inj.1 $hs; subst e)))
    catch _ => pure ()

namespace Std

variable {α β : Type}

/-! ## Strict weak orders -/

/-- A strict weak order, as Go's `sort` needs for `less`: asymmetric, and
"not less" is transitive. -/
def IsSWO (lt : α → α → Prop) : Prop :=
  (∀ x y, lt x y → ¬ lt y x) ∧ (∀ x y z, ¬ lt y x → ¬ lt z y → ¬ lt z x)

theorem IsSWO.irrefl {lt : α → α → Prop} (h : IsSWO lt) (x : α) : ¬ lt x x :=
  fun hx => h.1 x x hx hx

/-- The order of a key that is an integer is a strict weak order. -/
theorem isSWO_int (k : α → Int) : IsSWO (fun x y => k x < k y) :=
  ⟨fun x y h h' => by omega, fun x y z h1 h2 => by omega⟩

/-- The order of a key that is a `Int64` is a strict weak order. -/
theorem isSWO_int64 (k : α → Int64) : IsSWO (fun x y => k x < k y) := by
  refine ⟨fun x y h h' => ?_, fun x y z h1 h2 h3 => ?_⟩
  · simp only [Int64.lt_iff_toInt_lt] at *; omega
  · simp only [Int64.lt_iff_toInt_lt] at *; omega

/-- The order of a key in an ordered type is a strict weak order. -/
theorem isSWO_ordered [GoOrdered β] (k : α → β) : IsSWO (fun x y => k x < k y) :=
  ⟨fun x y h h' => GoOrdered.lt_irrefl _ (GoOrdered.lt_trans _ _ _ h h'),
   fun x y z h1 h2 =>
    (GoOrdered.not_lt_iff_le _ _).2 (GoOrdered.le_trans
      ((GoOrdered.not_lt_iff_le _ _).1 h1) ((GoOrdered.not_lt_iff_le _ _).1 h2))⟩

/-! ## Sort -/

/-- The value of `lt x y`, or `false` if the call panics. -/
def ltb (lt : α → α → GoM Bool) (x y : α) : Bool := GoM.valueD (lt x y) false

/-- The order for the merge sort: `x` goes before `y` unless `y < x`. -/
def leOf (lt : α → α → GoM Bool) (x y : α) : Bool := !ltb lt y x

/-- Call `g` on each element, in order. It panics if a call panics. -/
def forEachM (g : α → GoM Unit) : List α → GoM Unit
  | [] => pure ()
  | x :: xs => do g x; forEachM g xs

theorem forEachM_ok (g : α → GoM Unit) (l : List α) (h : ∀ x ∈ l, g x = pure ()) :
    forEachM g l = pure () := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [forEachM, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- Call `lt` on each pair of elements. Go calls it on some of these pairs, so
if no call panics here, none panics in Go. -/
def checkPairs (lt : α → α → GoM Bool) (l : List α) : GoM Unit :=
  forEachM (fun x => forEachM (fun y => do let _ ← lt x y; pure ()) l) l

/-- Each call of `lt` on two elements of `l` returns a value. -/
def PairsReturn (lt : α → α → GoM Bool) (l : List α) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, (lt x y).Returns

theorem checkPairs_ok (lt : α → α → GoM Bool) (l : List α) (h : PairsReturn lt l) :
    checkPairs lt l = pure () := by
  apply forEachM_ok
  intro x hx
  apply forEachM_ok
  intro y hy
  obtain ⟨b, hb⟩ := h x hx y hy
  simp [hb]

/-- The all-pairs check can fail on a comparison Go never makes, including
a self-comparison. A particular failure therefore proves neither a panic
nor a normal return. On return the result is still a permutation. Keep the
two algorithms distinct since they can visit different pairs. The executable
witness reports a placeholder before returning the original slice. -/
private opaque partialSort (stable : Bool) (a : Slice α) (lt : α → α → GoM Bool) :
    GoM { r : Slice α // r.data.toList.Perm a.data.toList } :=
  placeholder "partialSort" fun _ => pure ⟨a, List.Perm.refl _⟩

private def partialSortResult (stable : Bool) (a : Slice α) (lt : α → α → GoM Bool) :
    GoM (Slice α) := do
  let r ← partialSort stable a lt
  pure r.val

/-- Model for stable sorts with a total comparator on the two elements. -/
def sortBy (a : Slice α) (lt : α → α → GoM Bool) : GoM (Slice α) :=
  match checkPairs lt a.data.toList with
  | .error _ => partialSortResult true a lt
  | .ok () =>
    pure ⟨(a.data.toList.mergeSort (leOf lt)).toArray, by
      simp only [List.size_toArray, List.length_mergeSort, Array.length_toList]
      exact a.size_lt⟩

theorem leOf_trans (lt : α → α → GoM Bool) (h : IsSWO (fun x y => ltb lt x y = true)) :
    ∀ x y z, leOf lt x y = true → leOf lt y z = true → leOf lt x z = true := by
  intro x y z h1 h2
  simp only [leOf, Bool.not_eq_true'] at *
  cases hc : ltb lt z x
  · rfl
  · exact absurd hc (by simpa using h.2 x y z (by simpa using h1) (by simpa using h2))

theorem leOf_total (lt : α → α → GoM Bool) (h : IsSWO (fun x y => ltb lt x y = true)) :
    ∀ x y, (leOf lt x y || leOf lt y x) = true := by
  intro x y
  simp only [leOf, Bool.or_eq_true, Bool.not_eq_true']
  cases hxy : ltb lt y x
  · left; rfl
  · right
    cases hyx : ltb lt x y
    · rfl
    · exact absurd hyx (by simpa using h.1 y x hxy)

theorem sortBy_pairwise (lt : α → α → GoM Bool) (h : IsSWO (fun x y => ltb lt x y = true))
    (l : List α) : (l.mergeSort (leOf lt)).Pairwise (fun x y => leOf lt x y = true) :=
  List.pairwise_mergeSort (leOf_trans lt h) (leOf_total lt h) l

/-- The spec of `sortBy`: the result is a permutation, and if `lt` is a strict
weak order, it is sorted; if also the sort is stable, equal elements keep their
order (`stable`). -/
theorem sortBy_spec [Inhabited α] (a : Slice α) (lt : α → α → GoM Bool) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (lt x y).Returns ⦄ sortBy a lt
    ⦃ fun r => r.size = a.size ∧ r.data.toList.Perm a.data.toList ∧
      (IsSWO (fun x y => ltb lt x y = true) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size → ltb lt (r.at! q.toNat) (r.at! p.toNat) = false) ∧
      (IsSWO (fun x y => ltb lt x y = true) →
        ∀ x y, List.Sublist [x, y] a.data.toList → ltb lt y x = false → List.Sublist [x, y] r.data.toList) ⦄ := by
  apply triple_of
  intro h
  refine ⟨_, by simp only [sortBy, checkPairs_ok lt _ h]; rfl, ?_⟩
  refine ⟨by simp [Slice.size_eq], by simpa using List.mergeSort_perm _ _, fun hswo p q hpq => ?_, fun hswo x y hxy hlt => ?_⟩
  · have hs := sortBy_pairwise lt hswo a.data.toList
    have hlen : (a.data.toList.mergeSort (leOf lt)).length = a.data.size := by simp
    simp only [Slice.size_eq, List.size_toArray, hlen] at hpq
    have hp : p.toNat < (a.data.toList.mergeSort (leOf lt)).length := by rw [hlen]; omega
    have hq : q.toNat < (a.data.toList.mergeSort (leOf lt)).length := by rw [hlen]; omega
    simp only [at!_get?, List.getElem?_eq_getElem hp,
      List.getElem?_eq_getElem hq, Option.getD_some]
    by_cases heq : p = q
    · subst heq
      have := hswo.irrefl (a.data.toList.mergeSort (leOf lt))[p.toNat]
      simpa using this
    · have h := (List.pairwise_iff_getElem.mp hs) p.toNat q.toNat hp hq (by omega)
      simpa [leOf] using h
  · skip
    exact List.pair_sublist_mergeSort (leOf_trans lt hswo) (leOf_total lt hswo)
      (by simpa [leOf] using hlt) hxy

@[simp, go_simp] theorem cmpCompare_eq [GoOrdered α] (x y : α) : cmpCompare x y = pure (compare x y) := rfl

@[go_simp] theorem ltb_def (lt : α → α → GoM Bool) (x y : α) :
    ltb lt x y = GoM.valueD (lt x y) false := rfl

/-- The order of a key of integers is a strict weak order. The proof of a
sort by a key uses these facts: the simp lemmas below prove `IsSWO` for the
orders that the translator makes from `a[i].K < a[j].K` and `cmp.Compare`. -/
@[simp, go_simp] theorem isSWO_int_simp (k : α → Int) : IsSWO (fun x y => k x < k y) := isSWO_int k

@[simp, go_simp] theorem isSWO_int_flip (k : α → Int) : IsSWO (fun x y => k y < k x) :=
  ⟨fun x y h h' => by omega, fun x y z h1 h2 h3 => by omega⟩

@[simp, go_simp] theorem isSWO_ordered_simp [GoOrdered β] (k : α → β) :
    IsSWO (fun x y => k x < k y) := isSWO_ordered k

@[simp, go_simp] theorem compare_lt_iff [GoOrdered β] (x y : β) : (compare x y).toInt < 0 ↔ x < y := by
  have := compare_spec x y
  constructor
  · intro h
    have h2 : (compare x y).toInt = -1 := by omega
    exact this.2.1.1 h2
  · intro h
    have := this.2.1.2 h
    omega

@[simp, go_simp] theorem isSWO_compare [GoOrdered β] (k : α → β) :
    IsSWO (fun x y => (compare (k x) (k y)).toInt < 0) := by
  simp only [compare_lt_iff]; exact isSWO_ordered k

@[simp, go_simp] theorem isSWO_compare_flip [GoOrdered β] (k : α → β) :
    IsSWO (fun x y => (compare (k y) (k x)).toInt < 0) := by
  simp only [compare_lt_iff]
  exact ⟨fun x y h h' => GoOrdered.lt_irrefl _ (GoOrdered.lt_trans _ _ _ h h'),
   fun x y z h1 h2 =>
    (GoOrdered.not_lt_iff_le _ _).2 (GoOrdered.le_trans
      ((GoOrdered.not_lt_iff_le _ _).1 h2) ((GoOrdered.not_lt_iff_le _ _).1 h1))⟩

/-- Go `a[k]` for an index that is a mathematical integer in range: it does not panic. A contract
quantifier gives such an index (`Int64.ofInt k`). -/
@[simp, go_simp] theorem slice_get_ofInt [Inhabited α] (a : Slice α) (k : Int) (h0 : 0 ≤ k) (h1 : k < a.size) :
    a.get (Int64.ofInt k) = pure (a.at! k.toNat) := by
  have hs := a.size_lt
  have hk : (Int64.ofInt k).toInt = k := Int64.toInt_ofInt_of_le (by simp only [Slice.size] at h1; omega) (by simp only [Slice.size] at h1; omega)
  simp [Slice.get, hk, h0, h1]

@[simp, go_simp] theorem compare_nonneg_iff [GoOrdered β] (x y : β) : 0 ≤ (compare x y).toInt ↔ ¬ x < y := by
  rw [← Int.not_lt, compare_lt_iff]

/-- Check the strict weak order on the actual elements for the small
insertion-sort case. The compiled witness must not count as exact when
the callback breaks the order contract. -/
private def smallSortKnown (xs : List α) (lt : α → α → GoM Bool) : Bool :=
  xs.length ≤ 12 && xs.all fun x => xs.all fun y =>
    !(ltb lt x y && ltb lt y x) &&
      (ltb lt y x || xs.all fun z => ltb lt z y || !ltb lt z x)

/-- Go's unstable sorts do not promise a tie order. Even unfolding
`sortSlice` must only expose a permutation, sorted under a strict weak
order. The witness is for execution only. Above the insertion-sort cutoff,
it may differ from Go, so refutations must see a placeholder (#521).
[Go 1.24.11, sort/zsortfunc.go:61–75](https://github.com/golang/go/blob/go1.24.11/src/sort/zsortfunc.go#L61-L75) -/
opaque unstableResult (a : Slice α) (lt : α → α → GoM Bool) :
    { l : List α // l.Perm a.data.toList ∧
        (IsSWO (fun x y => ltb lt x y = true) →
          l.Pairwise (fun x y => leOf lt x y = true)) } :=
  let result : { l : List α // l.Perm a.data.toList ∧
        (IsSWO (fun x y => ltb lt x y = true) →
          l.Pairwise (fun x y => leOf lt x y = true)) } :=
    ⟨a.data.toList.mergeSort (leOf lt), List.mergeSort_perm _ _,
      fun hs => sortBy_pairwise lt hs _⟩
  if smallSortKnown a.data.toList lt then result else placeholder "unstableOrder" (fun _ => result)

private def unstableSort (a : Slice α) (lt : α → α → GoM Bool) : GoM (Slice α) :=
  match checkPairs lt a.data.toList with
  | .error _ => partialSortResult false a lt
  | .ok () =>
    let result := unstableResult a lt
    pure ⟨result.val.toArray, by
      rw [List.size_toArray, result.property.1.length_eq, Array.length_toList]
      exact a.size_lt⟩

/-- Go `sort.Slice(a, less)`. The slice is in-out.
Status: opaque permutation, sorted under a total strict weak order.
[Go 1.24.11, sort/slice.go:24–30](https://github.com/golang/go/blob/go1.24.11/src/sort/slice.go#L24-L30)
[Go 1.24.11, sort/sort.go:48–55](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L48-L55) -/
def sortSlice (a : Slice α) (lt : α → α → GoM Bool) : GoM (Slice α) := unstableSort a lt

/-- Go `sort.SliceStable(a, less)`. The slice is in-out.
Status: exact for an effect-free total strict weak order.
[Go 1.24.11, sort/slice.go:41–45](https://github.com/golang/go/blob/go1.24.11/src/sort/slice.go#L41-L45)
[Go 1.24.11, sort/sort.go:231–233](https://github.com/golang/go/blob/go1.24.11/src/sort/sort.go#L231-L233) -/
def sortSliceStable (a : Slice α) (lt : α → α → GoM Bool) : GoM (Slice α) := sortBy a lt

private theorem partialSortResult_perm {stable : Bool} {a r : Slice α} {lt : α → α → GoM Bool}
    (h : partialSortResult stable a lt = .ok r) : r.data.toList.Perm a.data.toList := by
  unfold partialSortResult at h
  cases he : partialSort stable a lt with
  | error e => rw [he] at h; cases h
  | ok v => rw [he] at h; cases h; exact v.property

/-- Even without totality, a normal return can only rearrange the input. -/
theorem sortSlice_perm_of_return {a r : Slice α} {lt : α → α → GoM Bool}
    (h : sortSlice a lt = .ok r) : r.data.toList.Perm a.data.toList := by
  unfold sortSlice unstableSort at h
  split at h
  · exact partialSortResult_perm h
  · cases h
    simpa using (unstableResult a lt).property.1

theorem sortSliceStable_perm_of_return {a r : Slice α} {lt : α → α → GoM Bool}
    (h : sortSliceStable a lt = .ok r) : r.data.toList.Perm a.data.toList := by
  unfold sortSliceStable sortBy at h
  split at h
  · exact partialSortResult_perm h
  · cases h
    simpa using List.mergeSort_perm a.data.toList (leOf lt)

/-- `sort.Slice`: the result is a permutation of `a`, and if `less` is a strict
weak order, it is sorted: no element is less than an element before it. The
order of equal elements is not known. -/
@[spec] theorem sortSlice_spec [Inhabited α] (a : Slice α) (lt : α → α → GoM Bool) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (lt x y).Returns ⦄ sortSlice a lt
    ⦃ fun r => r.size = a.size ∧ r.data.toList.Perm a.data.toList ∧
      (IsSWO (fun x y => ltb lt x y = true) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size → ltb lt (r.at! q.toNat) (r.at! p.toNat) = false) ⦄ :=
  by
    apply triple_of
    intro hp
    let result := unstableResult a lt
    have len := result.property.1.length_eq
    rw [Array.length_toList] at len
    refine ⟨_, by simp only [sortSlice, unstableSort, checkPairs_ok lt _ hp]; rfl,
      ?_, ?_, fun hs p q hpq => ?_⟩
    · simpa only [Slice.size_eq, List.size_toArray] using len
    · simpa using result.property.1
    · change (0 ≤ p ∧ p ≤ q) ∧ q < (result.val.toArray.size : Int) at hpq
      rw [List.size_toArray] at hpq
      have hp : p.toNat < result.val.length := by omega
      have hq : q.toNat < result.val.length := by omega
      dsimp only [result] at hp hq
      simp only [at!_get?, List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hq, Option.getD_some]
      by_cases he : p = q
      · subst he
        simpa using hs.irrefl result.val[p.toNat]
      · have h := List.pairwise_iff_getElem.mp (result.property.2 hs)
          p.toNat q.toNat hp hq (by omega)
        simpa [leOf] using h

/-- `sort.SliceStable`: also, an element `x` before `y` in `a` is before `y` in
the result if `y` is not less than `x`. -/
@[spec] theorem sortSliceStable_spec [Inhabited α] (a : Slice α) (lt : α → α → GoM Bool) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (lt x y).Returns ⦄ sortSliceStable a lt
    ⦃ fun r => r.size = a.size ∧ r.data.toList.Perm a.data.toList ∧
      (IsSWO (fun x y => ltb lt x y = true) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size → ltb lt (r.at! q.toNat) (r.at! p.toNat) = false) ∧
      (IsSWO (fun x y => ltb lt x y = true) →
        ∀ x y, List.Sublist [x, y] a.data.toList → ltb lt y x = false →
          List.Sublist [x, y] r.data.toList) ⦄ :=
  triple_of fun hp =>
    let ⟨r, hr, q⟩ := GoM.ok_of_triple (sortBy_spec a lt) hp
    ⟨r, hr, q⟩

/-- The order of a `cmp` function: `cmp(x, y) < 0`. -/
def cmpLt (cmp : α → α → GoM GoInt) (x y : α) : GoM Bool := do
  let c ← cmp x y
  pure (decide (c.toInt < 0))

theorem cmpLt_returns (cmp : α → α → GoM GoInt) (x y : α) :
    (cmpLt cmp x y).Returns ↔ (cmp x y).Returns := by
  unfold cmpLt
  cases h : cmp x y with
  | ok c => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | error e => exact ⟨fun ⟨v, hv⟩ => (by cases hv), fun ⟨v, hv⟩ => by cases hv⟩

theorem ltb_cmpLt (cmp : α → α → GoM GoInt) (x y : α) :
    ltb (cmpLt cmp) x y = decide ((GoM.valueD (cmp x y) 0).toInt < 0) := by
  unfold ltb cmpLt
  cases h : cmp x y with
  | ok c => rfl
  | error e =>
    show false = decide ((0 : Int64).toInt < 0)
    decide

theorem pairsReturn_cmpLt (cmp : α → α → GoM GoInt) (l : List α)
    (h : ∀ x ∈ l, ∀ y ∈ l, (cmp x y).Returns) : PairsReturn (cmpLt cmp) l :=
  fun x hx y hy => (cmpLt_returns cmp x y).2 (h x hx y hy)

/-- Go `slices.SortFunc(a, cmp)`. The slice is in-out.
Status: opaque permutation, sorted under a total strict weak order. Also used for the corresponding iterator sort on `slices.Values`.
[Go 1.24.11, slices/sort.go:30–33](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L30-L33)
[Go 1.24.11, slices/iter.go:71–75](https://github.com/golang/go/blob/go1.24.11/src/slices/iter.go#L71-L75) -/
def slicesSortFunc (a : Slice α) (cmp : α → α → GoM GoInt) : GoM (Slice α) := sortSlice a (cmpLt cmp)

/-- Go `slices.SortStableFunc(a, cmp)`. The slice is in-out.
Status: exact for an effect-free total strict weak order. Also used for the corresponding iterator sort on `slices.Values`.
[Go 1.24.11, slices/sort.go:37–39](https://github.com/golang/go/blob/go1.24.11/src/slices/sort.go#L37-L39)
[Go 1.24.11, slices/iter.go:81–85](https://github.com/golang/go/blob/go1.24.11/src/slices/iter.go#L81-L85) -/
def slicesSortStableFunc (a : Slice α) (cmp : α → α → GoM GoInt) : GoM (Slice α) :=
  sortBy a (cmpLt cmp)

/-- `slices.SortFunc`: the result is a permutation of `a`, and if `cmp(x, y) < 0`
is a strict weak order, it is sorted: `cmp` of an element and an element before
it is not less than 0. -/
@[spec] theorem slicesSortFunc_spec [Inhabited α] (a : Slice α) (cmp : α → α → GoM GoInt) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (cmp x y).Returns ⦄ slicesSortFunc a cmp
    ⦃ fun r => r.size = a.size ∧ r.data.toList.Perm a.data.toList ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size →
          ¬ ((GoM.valueD (cmp (r.at! q.toNat) (r.at! p.toNat)) 0).toInt < 0)) ⦄ :=
  triple_of fun hp =>
    let ⟨r, hr, q⟩ := GoM.ok_of_triple (sortSlice_spec a (cmpLt cmp)) (pairsReturn_cmpLt cmp _ hp)
    ⟨r, hr, q.1, q.2.1, fun hswo p q' hpq => by
      have := q.2.2 (by simpa [ltb_cmpLt] using hswo) p q' hpq
      simpa [ltb_cmpLt] using this⟩

/-- `slices.SortStableFunc`: also, an element `x` before `y` in `a` is before `y`
in the result if `cmp(y, x)` is not less than 0. -/
@[spec] theorem slicesSortStableFunc_spec [Inhabited α] (a : Slice α) (cmp : α → α → GoM GoInt) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (cmp x y).Returns ⦄ slicesSortStableFunc a cmp
    ⦃ fun r => r.size = a.size ∧ r.data.toList.Perm a.data.toList ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ p q : Int, (0 ≤ p ∧ p ≤ q) ∧ q < r.size →
          ¬ ((GoM.valueD (cmp (r.at! q.toNat) (r.at! p.toNat)) 0).toInt < 0)) ∧
      (IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0) →
        ∀ x y, List.Sublist [x, y] a.data.toList → ¬ ((GoM.valueD (cmp y x) 0).toInt < 0) →
          List.Sublist [x, y] r.data.toList) ⦄ :=
  triple_of fun hp =>
    let ⟨r, hr, q⟩ := GoM.ok_of_triple (sortBy_spec a (cmpLt cmp)) (pairsReturn_cmpLt cmp _ hp)
    ⟨r, hr, q.1, q.2.1, fun hswo p q' hpq => by
      have := q.2.2.1 (by simpa [ltb_cmpLt] using hswo) p q' hpq
      simpa [ltb_cmpLt] using this, fun hswo x y hxy hlt => by
      exact q.2.2.2 (by simpa [ltb_cmpLt] using hswo) x y hxy (by simpa [ltb_cmpLt] using hlt)⟩

/-- A stable sort preserves the entire subsequence selected by any one
equivalence class, including repeated elements. -/
theorem sortSliceStable_result (a : Slice α) (lt : α → α → GoM Bool)
    (hswo : IsSWO (fun x y => ltb lt x y = true)) :
    ⦃ PairsReturn lt a.data.toList ⦄ sortSliceStable a lt
    ⦃ fun r => r.data.toList = a.data.toList.mergeSort (leOf lt) ∧
      ∀ keep : α → Bool, (∀ x y, keep x → keep y → ltb lt x y = false) →
        r.data.toList.filter keep = a.data.toList.filter keep ⦄ := by
  apply triple_of
  intro hp
  refine ⟨_, by simp only [sortSliceStable, sortBy, checkPairs_ok lt _ hp]; rfl,
    by simp, ?_⟩
  intro keep hk
  simp only
  have hs : (a.data.toList.filter keep).Pairwise (fun x y => leOf lt x y = true) := by
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    simp [leOf, hk y x (List.mem_filter.mp hy).2 (List.mem_filter.mp hx).2]
  have sub := List.sublist_mergeSort (leOf_trans lt hswo) (leOf_total lt hswo)
    hs List.filter_sublist
  have sub' := sub.filter keep
  rw [List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp hx).2)] at sub'
  exact (sub'.eq_of_length (((List.mergeSort_perm _ _).filter keep).length_eq.symm)).symm

/-- The same stability guarantee for a three-way comparison. -/
theorem slicesSortStableFunc_result (a : Slice α) (cmp : α → α → GoM GoInt)
    (hswo : IsSWO (fun x y => (GoM.valueD (cmp x y) 0).toInt < 0)) :
    ⦃ ∀ x ∈ a.data.toList, ∀ y ∈ a.data.toList, (cmp x y).Returns ⦄
    slicesSortStableFunc a cmp
    ⦃ fun r => r.data.toList = a.data.toList.mergeSort (leOf (cmpLt cmp)) ∧
      ∀ keep : α → Bool, (∀ x y, keep x → keep y → 0 ≤ (GoM.valueD (cmp x y) 0).toInt) →
        r.data.toList.filter keep = a.data.toList.filter keep ⦄ := by
  apply triple_of
  intro hp
  obtain ⟨r, hr, he, hstable⟩ := GoM.ok_of_triple
    (sortSliceStable_result a (cmpLt cmp) (by simpa [ltb_cmpLt] using hswo))
    (pairsReturn_cmpLt cmp _ hp)
  refine ⟨r, hr, he, fun keep hk => hstable keep ?_⟩
  intro x y hx hy
  simp [ltb_cmpLt, Int.not_lt.mpr (hk x y hx hy)]

/-! ## Search -/

/-- The binary search of Go `sort.Search`, on the integers `i` to `j`. -/
def searchAux (f : GoInt → GoM Bool) (i j : Int) : GoM Int :=
  if hij : i < j then do
    let h := (i + j) / 2
    if (← f (Int64.ofInt h)) then searchAux f i h else searchAux f (h + 1) j
  else pure i
termination_by (j - i).toNat
decreasing_by all_goals omega

/-- Go `sort.Search(n, f)`: the smallest `i` from 0 to `n` where `f(i)` is true,
if `f` is false and then true. It is the loop of Go, so the result is the same
for each `f`.
Status: exact search loop, first match requires a monotone predicate.
[Go 1.24.11, sort/search.go:58–73](https://github.com/golang/go/blob/go1.24.11/src/sort/search.go#L58-L73) -/
def sortSearch (n : GoInt) (f : GoInt → GoM Bool) : GoM GoInt := do
  let r ← searchAux f 0 n.toInt
  pure (Int64.ofInt r)

theorem searchAux_spec (f : GoInt → GoM Bool) (n : Int)
    (hmono : ∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < n →
      GoM.valueD (f (Int64.ofInt k1)) false = true → GoM.valueD (f (Int64.ofInt k2)) false = true) :
    ∀ (m : Nat) (i j : Int), (j - i).toNat = m → 0 ≤ i → i ≤ j → j ≤ n →
      (∀ k : Int, i ≤ k → k < j → (f (Int64.ofInt k)).Returns) →
      (∀ k : Int, 0 ≤ k → k < i → GoM.valueD (f (Int64.ofInt k)) false = false) →
      (j < n → GoM.valueD (f (Int64.ofInt j)) false = true) →
      ∃ r : Int, searchAux f i j = pure r ∧ i ≤ r ∧ r ≤ j ∧
        (∀ k : Int, 0 ≤ k → k < r → GoM.valueD (f (Int64.ofInt k)) false = false) ∧
        (r < n → GoM.valueD (f (Int64.ofInt r)) false = true) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i j hm hi hij hjn hret hlo hhi
    rw [searchAux]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      obtain ⟨b, hb⟩ := hret ((i + j) / 2) (by omega) (by omega)
      have hv : GoM.valueD (f (Int64.ofInt ((i + j) / 2))) false = b := GoM.valueD_eq_of hb
      cases b with
      | true =>
        obtain ⟨r, hr, h1, h2, h3, h4⟩ := ih (((i + j) / 2 - i).toNat) (by omega) i ((i + j) / 2) rfl hi
          (by omega) (by omega) (fun k hk1 hk2 => hret k hk1 (by omega)) hlo (fun _ => hv)
        refine ⟨r, ?_, h1, by omega, h3, h4⟩
        simp only [hb, bind, Except.bind, pure, Except.pure, ite_true]
        exact hr
      | false =>
        have hlo' : ∀ k : Int, 0 ≤ k → k < (i + j) / 2 + 1 →
            GoM.valueD (f (Int64.ofInt k)) false = false := by
          intro k hk0 hk1
          by_cases hki : k < i
          · exact hlo k hk0 hki
          · cases hfk : GoM.valueD (f (Int64.ofInt k)) false
            · rfl
            · have := hmono k ((i + j) / 2) hk0 (by omega) (by omega) hfk
              rw [hv] at this
              exact absurd this (by simp)
        obtain ⟨r, hr, h1, h2, h3, h4⟩ := ih ((j - ((i + j) / 2 + 1)).toNat) (by omega) ((i + j) / 2 + 1) j rfl
          (by omega) (by omega) hjn (fun k hk1 hk2 => hret k (by omega) hk2) hlo' hhi
        refine ⟨r, ?_, by omega, h2, h3, h4⟩
        simp only [hb, bind, Except.bind, pure, Except.pure]
        exact hr
    · simp only [hlt, ↓reduceDIte]
      have : i = j := by omega
      subst this
      exact ⟨i, rfl, Int.le_refl _, Int.le_refl _, hlo, hhi⟩

theorem searchAux_ok (f : GoInt → GoM Bool) :
    ∀ (m : Nat) (i j : Int), (j - i).toNat = m →
      (∀ k : Int, i ≤ k → k < j → (f (Int64.ofInt k)).Returns) →
      ∃ r : Int, searchAux f i j = pure r ∧ i ≤ r ∧ (i ≤ j → r ≤ j) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i j hm hret
    rw [searchAux]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      obtain ⟨b, hb⟩ := hret ((i + j) / 2) (by omega) (by omega)
      cases b with
      | true =>
        obtain ⟨r, hr, h1, h2⟩ := ih (((i + j) / 2 - i).toNat) (by omega) i ((i + j) / 2) rfl
          (fun k hk1 hk2 => hret k hk1 (by omega))
        refine ⟨r, ?_, h1, fun _ => by have := h2 (by omega); omega⟩
        simp only [hb, bind, Except.bind, pure, Except.pure, ite_true]
        exact hr
      | false =>
        obtain ⟨r, hr, h1, h2⟩ := ih ((j - ((i + j) / 2 + 1)).toNat) (by omega) ((i + j) / 2 + 1) j rfl
          (fun k hk1 hk2 => hret k (by omega) hk2)
        refine ⟨r, ?_, by omega, fun _ => h2 (by omega)⟩
        simp only [hb, bind, Except.bind, pure, Except.pure]
        exact hr
    · simp only [hlt, ↓reduceDIte]
      exact ⟨i, rfl, Int.le_refl _, fun h => by omega⟩

/-- Go `sort.Search(n, f)`: the result is from 0 to `n` (0 if `n` is not
positive). If `f` is false and then true for the indexes from 0 to `n - 1`, then
`f` is false for each index less than the result, and true at the result
if it is less than `n`. -/
@[spec] theorem sortSearch_spec (n : GoInt) (f : GoInt → GoM Bool) :
    ⦃ ∀ k : Int, 0 ≤ k → k < n.toInt → (f (Int64.ofInt k)).Returns ⦄ sortSearch n f
    ⦃ fun r => 0 ≤ r.toInt ∧ (0 ≤ n.toInt → r.toInt ≤ n.toInt) ∧ (n.toInt ≤ 0 → r.toInt = 0) ∧
      ((∀ k1 k2 : Int, 0 ≤ k1 → k1 ≤ k2 → k2 < n.toInt →
        GoM.valueD (f (Int64.ofInt k1)) false = true → GoM.valueD (f (Int64.ofInt k2)) false = true) →
        (∀ k : Int, 0 ≤ k → k < r.toInt → GoM.valueD (f (Int64.ofInt k)) false = false) ∧
        (r.toInt < n.toInt → GoM.valueD (f (Int64.ofInt r.toInt)) false = true)) ⦄ := by
  apply triple_of
  intro hp
  have hn1 := n.toInt_lt
  have hn2 := n.le_toInt
  by_cases hneg : n.toInt ≤ 0
  · have hsr : searchAux f 0 n.toInt = pure 0 := by
      rw [searchAux]; simp only [show ¬ ((0:Int) < n.toInt) by omega, ↓reduceDIte]
    refine ⟨Int64.ofInt 0, by simp [sortSearch, hsr, bind, Except.bind, pure, Except.pure], ?_⟩
    have h0 : (Int64.ofInt 0).toInt = 0 := Int64.toInt_ofInt_of_le (by omega) (by omega)
    rw [h0]
    exact ⟨Int.le_refl _, fun h => by omega, fun _ => rfl,
      fun _ => ⟨fun k hk0 hk1 => by omega, fun h => by omega⟩⟩
  · obtain ⟨r, hr, h1, h2⟩ := searchAux_ok f _ 0 n.toInt rfl (fun k hk0 hk1 => hp k hk0 hk1)
    have h2 := h2 (by omega)
    have hro : (Int64.ofInt r).toInt = r := Int64.toInt_ofInt_of_le (by omega) (by omega)
    refine ⟨Int64.ofInt r, by simp [sortSearch, hr, bind, Except.bind, pure, Except.pure], ?_⟩
    rw [hro]
    refine ⟨h1, fun _ => h2, fun h => by omega, fun hmono => ?_⟩
    obtain ⟨r', hr', _, _, h3, h4⟩ := searchAux_spec f n.toInt hmono _ 0 n.toInt rfl (Int.le_refl _)
      (by omega) (Int.le_refl _) (fun k hk0 hk1 => hp k hk0 hk1) (fun k hk0 hk1 => by omega)
      (fun h => by omega)
    have : r' = r := by
      have := hr.symm.trans hr'
      simpa [pure, Except.pure] using this.symm
    subst this
    exact ⟨h3, h4⟩

/-- A monotone predicate determines the entire search partition. In
particular the sentinel n is returned exactly when no index matches. -/
theorem sortSearch_partition (n : GoInt) (f : GoInt → GoM Bool) (hn : 0 ≤ n.toInt)
    (hmono : ∀ i j : Int, 0 ≤ i → i ≤ j → j < n.toInt →
      GoM.valueD (f (Int64.ofInt i)) false = true →
      GoM.valueD (f (Int64.ofInt j)) false = true) :
    ⦃ ∀ i : Int, 0 ≤ i → i < n.toInt → (f (Int64.ofInt i)).Returns ⦄ sortSearch n f
    ⦃ fun r => 0 ≤ r.toInt ∧ r.toInt ≤ n.toInt ∧
        (∀ i : Int, 0 ≤ i → i < n.toInt →
          (GoM.valueD (f (Int64.ofInt i)) false = true ↔ r.toInt ≤ i)) ∧
        (r = n ↔ ∀ i : Int, 0 ≤ i → i < n.toInt →
          GoM.valueD (f (Int64.ofInt i)) false = false) ⦄ := by
  apply triple_of
  intro hp
  obtain ⟨r, hr, lo, hi, _, hs⟩ := GoM.ok_of_triple (sortSearch_spec n f) hp
  obtain ⟨before, hit⟩ := hs hmono
  specialize hi hn
  refine ⟨r, hr, lo, hi, fun i hi0 hin => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ht
    by_cases h : r.toInt ≤ i
    · exact h
    · rw [before i hi0 (by omega)] at ht
      contradiction
  · intro h
    exact hmono _ _ lo h hin (hit (by omega))
  · rintro rfl
    exact before
  · intro h
    by_cases hlt : r.toInt < n.toInt
    · have := h _ lo hlt
      rw [hit hlt] at this
      contradiction
    · exact Int64.toInt_inj.mp (by omega)

/-! ## IndexFunc, ContainsFunc, DeleteFunc -/

/-- The index of the first element of `l` where `p` is true, or `none`. -/
def firstIdx (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: l => if p x then some 0 else (firstIdx p l).map (· + 1)

theorem firstIdx_some (p : α → Bool) (l : List α) (n : Nat) (h : firstIdx p l = some n) :
    ∃ hn : n < l.length, p l[n] = true ∧ ∀ k (hk : k < n), p (l[k]'(by omega)) = false := by
  induction l generalizing n with
  | nil => simp [firstIdx] at h
  | cons x l ih =>
    simp only [firstIdx] at h
    split at h
    · rename_i hx
      cases h; exact ⟨by simp, by simpa using hx, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · rename_i hx
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hlt, hv, hbefore⟩ := ih m hm
      refine ⟨by simp; omega, by simpa using hv, fun k hk => ?_⟩
      cases k with
      | zero => simpa using hx
      | succ k => simpa using hbefore k (by omega)

theorem firstIdx_none (p : α → Bool) (l : List α) (h : firstIdx p l = none) :
    ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [firstIdx] at h
    split at h
    · cases h
    · rename_i hx
      simp only [Option.map_eq_none_iff] at h
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa using hx
      · exact ih h y hy

/-- The first index in `l` where `f` is true, or none. It stops at the first. -/
def indexFuncList (f : α → GoM Bool) : List α → GoM (Option Nat)
  | [] => pure none
  | x :: l => do
    if (← f x) then pure (some 0) else do
      let r ← indexFuncList f l
      pure (r.map (· + 1))

theorem indexFuncList_ok (f : α → GoM Bool) (l : List α) (h : ∀ x ∈ l, (f x).Returns) :
    indexFuncList f l = pure (firstIdx (fun x => GoM.valueD (f x) false) l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, hb⟩ := h x (by simp)
    have ih := ih (fun y hy => h y (by simp [hy]))
    have hv : GoM.valueD (f x) false = b := GoM.valueD_eq_of hb
    cases b with
    | true => simp [indexFuncList, firstIdx, hb, GoM.valueD, bind, Except.bind, pure, Except.pure]
    | false =>
      simp only [indexFuncList, firstIdx, hb, bind, Except.bind, pure, Except.pure]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]; rfl

/-- Go `slices.IndexFunc(s, f)`: the index of the first element where `f` is
true, or -1.
Status: exact for total effect-free predicates.
[Go 1.24.11, slices/slices.go:107–114](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L107-L114) -/
def slicesIndexFunc (s : Slice α) (f : α → GoM Bool) : GoM GoInt := do
  match ← indexFuncList f s.data.toList with
  | some i => pure (Int64.ofNat i)
  | none => pure (-1)

theorem indexFunc_spec [Inhabited α] (s : Slice α) (p : α → Bool) :
    let r : GoInt := match firstIdx p s.data.toList with
      | some i => Int64.ofNat i
      | none => -1
    (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
      (∀ i : Int, (0 ≤ i ∧ i < r.toInt) → p (s.at! i.toNat) = false) ∧
      (0 ≤ r.toInt → p (s.at! r.toInt.toNat) = true) ∧
      (r.toInt = -1 → ∀ i : Int, (0 ≤ i ∧ i < s.size) → p (s.at! i.toNat) = false) := by
  intro r
  have hsz := s.size_lt
  simp only [r]
  split
  · rename_i n hn
    obtain ⟨hlt, hv, hbefore⟩ := firstIdx_some p _ n hn
    simp only [Array.length_toList] at hlt
    have hr : (Int64.ofNat n).toInt = n := toInt_ofNat_lt n (by omega)
    rw [hr]
    refine ⟨⟨by omega, by simp only [Slice.size]; omega⟩, fun i hi => ?_, fun _ => ?_, fun h => by omega⟩
    · rw [at!_lt _ _ (by omega)]
      have := hbefore i.toNat (by omega)
      simpa using this
    · rw [Int.toNat_natCast, at!_lt _ _ hlt]; simpa using hv
  · rename_i hn
    have hnot := firstIdx_none p _ hn
    have hm : (-1 : Int64).toInt = -1 := by decide
    rw [hm]
    refine ⟨⟨by omega, by omega⟩, fun i hi => by omega, fun h => by omega, fun _ i hi => ?_⟩
    exact hnot _ ((mem_iff_at s (s.at! i.toNat)).2 ⟨i, hi, rfl⟩)

@[spec] theorem slicesIndexFunc_spec [Inhabited α] (s : Slice α) (f : α → GoM Bool) :
    ⦃ ∀ x ∈ s.data.toList, (f x).Returns ⦄ slicesIndexFunc s f
    ⦃ fun r => (-1 ≤ r.toInt ∧ r.toInt < (s.size : Int)) ∧
        (∀ i : Int, (0 ≤ i ∧ i < r.toInt) → GoM.valueD (f (s.at! i.toNat)) false = false) ∧
        (0 ≤ r.toInt → GoM.valueD (f (s.at! r.toInt.toNat)) false = true) ∧
        (r.toInt = -1 → ∀ i : Int, (0 ≤ i ∧ i < s.size) → GoM.valueD (f (s.at! i.toNat)) false = false) ⦄ := by
  apply triple_of
  intro h
  refine ⟨_, ?_, indexFunc_spec s (fun x => GoM.valueD (f x) false)⟩
  simp only [slicesIndexFunc, indexFuncList_ok f _ h]
  cases firstIdx (fun x => GoM.valueD (f x) false) s.data.toList <;> rfl

/-- Go `slices.ContainsFunc(s, f)`: `IndexFunc(s, f) >= 0`.
Status: exact for total effect-free predicates.
[Go 1.24.11, slices/slices.go:123–125](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L123-L125) -/
def slicesContainsFunc (s : Slice α) (f : α → GoM Bool) : GoM Bool := do
  let i ← slicesIndexFunc s f
  pure (decide (0 ≤ i.toInt))

@[spec] theorem slicesContainsFunc_spec [Inhabited α] (s : Slice α) (f : α → GoM Bool) :
    ⦃ ∀ x ∈ s.data.toList, (f x).Returns ⦄ slicesContainsFunc s f
    ⦃ fun r => r = true ↔ ∃ i : Int, (0 ≤ i ∧ i < s.size) ∧ GoM.valueD (f (s.at! i.toNat)) false = true ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, hs⟩ := GoM.ok_of_triple (slicesIndexFunc_spec s f) h
  refine ⟨_, by simp only [slicesContainsFunc, hr]; rfl, ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hs
  simp only [decide_eq_true_eq]
  constructor
  · intro h0
    exact ⟨r.toInt, ⟨h0, h2⟩, h4 h0⟩
  · rintro ⟨i, hi, hfi⟩
    by_cases h0 : 0 ≤ r.toInt
    · exact h0
    have : r.toInt = -1 := by omega
    have := h5 this i hi
    rw [this] at hfi
    exact absurd hfi (by simp)

/-- Evaluating the suffix after the first match is unnecessary, even if
a later callback would panic. -/
theorem indexFuncList_first (f : α → GoM Bool) (before : List α) (x : α)
    (after : List α) (h : ∀ y ∈ before, f y = pure false) (hx : f x = pure true) :
    indexFuncList f (before ++ x :: after) = pure (some before.length) := by
  induction before with
  | nil => simp [indexFuncList, hx]
  | cons y ys ih =>
    have hy := h y (by simp)
    have hs := ih (fun z hz => h z (by simp [hz]))
    simp [indexFuncList, hy, hs]

theorem slicesIndexFunc_first (s : Slice α) (f : α → GoM Bool)
    (before : List α) (x : α) (after : List α)
    (hs : s.data.toList = before ++ x :: after)
    (h : ∀ y ∈ before, f y = pure false) (hx : f x = pure true) :
    slicesIndexFunc s f = pure (Int64.ofNat before.length) := by
  simp [slicesIndexFunc, hs, indexFuncList_first f before x after h hx]

theorem slicesContainsFunc_first (s : Slice α) (f : α → GoM Bool)
    (before : List α) (x : α) (after : List α)
    (hs : s.data.toList = before ++ x :: after)
    (h : ∀ y ∈ before, f y = pure false) (hx : f x = pure true) :
    slicesContainsFunc s f = pure true := by
  have hb : before.length < 2 ^ 63 := by
    have he := congrArg List.length hs
    have := s.size_lt
    simp only [Array.length_toList, List.length_append, List.length_cons] at he
    omega
  simp [slicesContainsFunc, slicesIndexFunc_first s f before x after hs h hx,
    toInt_ofNat_lt before.length hb]

/-- Remove the elements where `del` is true. It calls `del` on each element. -/
def filterOutM (del : α → GoM Bool) : List α → GoM (List α)
  | [] => pure []
  | x :: l => do
    let b ← del x
    let rest ← filterOutM del l
    pure (if b then rest else x :: rest)

theorem filterOutM_ok (del : α → GoM Bool) (l : List α) (h : ∀ x ∈ l, (del x).Returns) :
    filterOutM del l = pure (l.filter (fun x => !GoM.valueD (del x) false)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, hb⟩ := h x (by simp)
    have ih := ih (fun y hy => h y (by simp [hy]))
    have hv : GoM.valueD (del x) false = b := GoM.valueD_eq_of hb
    simp only [filterOutM, hb, ih, bind, Except.bind, pure, Except.pure, List.filter_cons]
    cases b <;> rfl

/-- Go `slices.DeleteFunc(s, del)`: the elements where `del` is false, in
order. The caller must write `v = slices.DeleteFunc(v, del)` (see
`slices.Delete`).
Status: exact retained values under the slice sharing restrictions.
[Go 1.24.11, slices/slices.go:236–250](https://github.com/golang/go/blob/go1.24.11/src/slices/slices.go#L236-L250) -/
def slicesDeleteFunc (s : Slice α) (del : α → GoM Bool) : GoM (Slice α) := do
  let l ← filterOutM del s.data.toList
  if h : l.length < 2 ^ 63 then pure ⟨l.toArray, by simpa using h⟩ else throw (.panic "slice too long")

theorem deleteFunc_post [Inhabited α] (s : Slice α) (del : α → GoM Bool) (r : Slice α)
    (hr : r.data.toList = s.data.toList.filter (fun x => !GoM.valueD (del x) false)) :
    r.data.toList = s.data.toList.filter (fun x => !GoM.valueD (del x) false) ∧
        r.size ≤ s.size ∧
        (∀ i : Int, (0 ≤ i ∧ i < r.size) → GoM.valueD (del (r.at! i.toNat)) false = false) ∧
        (∀ i : Int, (0 ≤ i ∧ i < s.size) → GoM.valueD (del (s.at! i.toNat)) false = false →
          ∃ j : Int, (0 ≤ j ∧ j < r.size) ∧ r.at! j.toNat = s.at! i.toNat) := by
  refine ⟨hr, ?_, fun i hi => ?_, fun i hi hdel => ?_⟩
  · have := List.length_filter_le (fun x => !GoM.valueD (del x) false) s.data.toList
    rw [← hr] at this
    simpa [Slice.size_eq] using this
  · have hm := (mem_iff_at r (r.at! i.toNat)).2 ⟨i, hi, rfl⟩
    rw [hr] at hm
    have := (List.mem_filter.1 hm).2
    simpa using this
  · have hm := (mem_iff_at s (s.at! i.toNat)).2 ⟨i, hi, rfl⟩
    have hm' : s.at! i.toNat ∈ r.data.toList := by
      rw [hr]; exact List.mem_filter.2 ⟨hm, by simp [hdel]⟩
    exact (mem_iff_at r _).1 hm'

@[spec] theorem slicesDeleteFunc_spec [Inhabited α] (s : Slice α) (del : α → GoM Bool) :
    ⦃ ∀ x ∈ s.data.toList, (del x).Returns ⦄ slicesDeleteFunc s del
    ⦃ fun r => r.data.toList = s.data.toList.filter (fun x => !GoM.valueD (del x) false) ∧
        r.size ≤ s.size ∧
        (∀ i : Int, (0 ≤ i ∧ i < r.size) → GoM.valueD (del (r.at! i.toNat)) false = false) ∧
        (∀ i : Int, (0 ≤ i ∧ i < s.size) → GoM.valueD (del (s.at! i.toNat)) false = false →
          ∃ j : Int, (0 ≤ j ∧ j < r.size) ∧ r.at! j.toNat = s.at! i.toNat) ⦄ := by
  apply triple_of
  intro h
  have hlen : (s.data.toList.filter (fun x => !GoM.valueD (del x) false)).length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by simpa using s.size_lt)
  refine ⟨⟨(s.data.toList.filter (fun x => !GoM.valueD (del x) false)).toArray, by simpa using hlen⟩,
    ?_, deleteFunc_post s del _ (by simp)⟩
  simp only [slicesDeleteFunc, filterOutM_ok del _ h, bind, Except.bind, pure, Except.pure]
  simp [hlen]

end Std
end Go2Lean
