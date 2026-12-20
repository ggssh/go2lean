/-
The model of `strings.NewReplacer` and `(*strings.Replacer).Replace` (issue
#116).

| Go | Model |
|---|---|
| `strings.NewReplacer(old1, new1, …)` | `Std.stringsNewReplacer` (`Strings.replacerOf`) |
| `r.Replace(s)` | `Std.replacerReplace` (`Strings.replacerText`) |

A `*strings.Replacer` is an `Option Replacer`: nil, or the pairs of old and
new strings in the order of the arguments. `strings.NewReplacer` panics on
an odd number of arguments, as Go does.

`Replace` reads `s` from the left. At each position it takes the first pair,
in the order of the arguments, whose old string is a prefix of the rest of
`s`. It writes the new string and goes on after the old string, so it does
not read the new string again. An empty old string matches at each
position, also at the end of `s`. After an empty match at a position, Go
looks there again for a pair with an old string that is not empty; if there
is none, it writes the byte and goes on (`genericReplacer.WriteString` and
its `prevMatchEmpty`). Go uses other algorithms for some pairs (one pair
with an old string of two bytes or more, or old strings of one byte each);
they give the same text.
-/
import Go2Lean.StringsMore

open Std.WP

namespace Go2Lean

/-- A `strings.Replacer`: the old and new strings, in the order of the
arguments of `strings.NewReplacer`. The zero value has no pairs.
[Go 1.24.11 strings.Replacer](https://github.com/golang/go/blob/go1.24.11/src/strings/replace.go#L12-L18).
Status: exact for replacement, omitting the private cache. -/
structure Replacer where
  pairs : List (GoString × GoString) := []
  deriving Inhabited

instance : GoShow Replacer := ⟨fun _ => "{}"⟩

namespace Strings

/-- The pairs of the arguments `old1, new1, old2, new2, …`. -/
def replPairs : List GoString → List (GoString × GoString)
  | a :: b :: rest => (a, b) :: replPairs rest
  | _ => []

/-- The `Replacer` of `strings.NewReplacer(oldnew...)`, for an even number
of arguments. -/
def replacerOf (oldnew : List GoString) : Replacer := ⟨replPairs oldnew⟩

/-- The pairs of a `Replacer`, as bytes. -/
def bytePairs (r : Replacer) : List (List UInt8 × List UInt8) :=
  r.pairs.map fun p => (p.1.data.toList, p.2.data.toList)

/-- The first pair whose old string is a prefix of `l`. With `noEmpty`, a
pair with an empty old string does not match. -/
def firstMatch (ps : List (List UInt8 × List UInt8)) (l : List UInt8) (noEmpty : Bool) :
    Option (List UInt8 × List UInt8) :=
  ps.find? fun p => (!noEmpty || !p.1.isEmpty) && p.1.isPrefixOf l

/-- `Replace` on the bytes `l`. `skip` is the number of bytes of a match
that are still to skip. The recursion is on `l`, so the kernel can compute
it. See the Go 1.24.11 [priority lookup](https://github.com/golang/go/blob/go1.24.11/src/strings/replace.go#L221-L255)
and [empty match handling](https://github.com/golang/go/blob/go1.24.11/src/strings/replace.go#L336-L376). -/
def replacerAux (ps : List (List UInt8 × List UInt8)) : List UInt8 → Nat → List UInt8
  | [], 0 =>
    match firstMatch ps [] false with
    | some p => p.2
    | none => []
  | [], _ + 1 => []
  | _ :: rest, k + 1 => replacerAux ps rest k
  | c :: rest, 0 =>
    match firstMatch ps (c :: rest) false with
    | some p =>
      if p.1.isEmpty then
        p.2 ++ match firstMatch ps (c :: rest) true with
          | some q => q.2 ++ replacerAux ps rest (q.1.length - 1)
          | none => c :: replacerAux ps rest 0
      else p.2 ++ replacerAux ps rest (p.1.length - 1)
    | none => c :: replacerAux ps rest 0

/-- Go `r.Replace(s)`, as bytes. -/
def replacerBytes (r : Replacer) (s : GoString) : List UInt8 := replacerAux (bytePairs r) s.data.toList 0

/-- The longest new string of the pairs. -/
def maxNew (r : Replacer) : Nat := (r.pairs.map fun p => p.2.size).foldr max 0

/-- Go `r.Replace(s)` for a `*Replacer` `r`, for specs: the result when it
does not panic. -/
def replacerText (r : Option Replacer) (s : GoString) : GoString :=
  match r with
  | some x => GoString.ofBytes (replacerBytes x s)
  | none => default

/-- The condition of `Replace`: `r` is not nil, and the result is short
enough to be a string (a bound, from the longest new string). -/
def replacerFits (r : Option Replacer) (s : GoString) : Prop :=
  match r with
  | some x => (s.size + 1) * (2 * maxNew x + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 40 ∧ maxNew x < 2 ^ 20)
  | none => False

/-- The second case of `replacerFits` is in the first. It has no product,
so `omega` can prove it. -/
theorem replacerFits_bound (x : Replacer) (s : GoString)
    (h : (s.size + 1) * (2 * maxNew x + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 40 ∧ maxNew x < 2 ^ 20)) :
    (s.size + 1) * (2 * maxNew x + 1) < 2 ^ 63 := by
  rcases h with h | ⟨h1, h2⟩
  · exact h
  · calc (s.size + 1) * (2 * maxNew x + 1) ≤ 2 ^ 40 * 2 ^ 21 :=
          Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 63 := by decide

@[simp, go_simp] theorem replacerFits_some (x : Replacer) (s : GoString) :
    replacerFits (some x) s ↔
      (s.size + 1) * (2 * maxNew x + 1) < 2 ^ 63 ∨ (s.size < 2 ^ 40 ∧ maxNew x < 2 ^ 20) := Iff.rfl

@[simp, go_simp] theorem replacerFits_none (s : GoString) : replacerFits none s ↔ False := Iff.rfl

@[simp, go_simp] theorem replPairs_cons_cons (a b : GoString) (rest : List GoString) :
    replPairs (a :: b :: rest) = (a, b) :: replPairs rest := rfl

@[simp, go_simp] theorem replPairs_nil : replPairs [] = [] := rfl

@[simp, go_simp] theorem replPairs_single (a : GoString) : replPairs [a] = [] := rfl

@[simp, go_simp] theorem replacerOf_pairs (oldnew : List GoString) :
    (replacerOf oldnew).pairs = replPairs oldnew := rfl

@[simp, go_simp] theorem maxNew_replacerOf (oldnew : List GoString) :
    maxNew (replacerOf oldnew) = ((replPairs oldnew).map fun p => p.2.size).foldr max 0 := rfl

theorem firstMatch_mem {ps : List (List UInt8 × List UInt8)} {l : List UInt8} {b : Bool}
    {p : List UInt8 × List UInt8} (h : firstMatch ps l b = some p) : p ∈ ps :=
  List.mem_of_find?_eq_some h

theorem firstMatch_prefix {ps : List (List UInt8 × List UInt8)} {l : List UInt8} {b : Bool}
    {p : List UInt8 × List UInt8} (h : firstMatch ps l b = some p) : p.1 <+: l := by
  have := List.find?_some h
  simp only [Bool.and_eq_true] at this
  exact List.isPrefixOf_iff_prefix.1 this.2

/-- The bytes of the result are at most `2 * M + 1` for each byte of `l`
and for the end, where `M` is the longest new string. -/
theorem length_replacerAux (ps : List (List UInt8 × List UInt8)) (M : Nat)
    (hM : ∀ p ∈ ps, p.2.length ≤ M) (l : List UInt8) (k : Nat) :
    (replacerAux ps l k).length ≤ (l.length + 1) * (2 * M + 1) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero =>
      simp only [replacerAux]
      split
      · rename_i p hp
        have := hM p (firstMatch_mem hp)
        simp only [List.length_nil]
        omega
      · simp
    | succ k => simp [replacerAux]
  | cons c rest ih =>
    have hs : (rest.length + 1 + 1) * (2 * M + 1) = (rest.length + 1) * (2 * M + 1) + (2 * M + 1) :=
      Nat.succ_mul _ _
    simp only [List.length_cons]
    rw [hs]
    cases k with
    | succ k => simp only [replacerAux]; have := ih k; omega
    | zero =>
      simp only [replacerAux]
      split
      · rename_i p hp
        have hp2 := hM p (firstMatch_mem hp)
        split
        · split
          · rename_i q hq
            have hq2 := hM q (firstMatch_mem hq)
            have := ih (q.1.length - 1)
            simp only [List.length_append]
            omega
          · have := ih 0
            simp only [List.length_append, List.length_cons]
            omega
        · have := ih (p.1.length - 1)
          simp only [List.length_append]
          omega
      · have := ih 0
        simp only [List.length_cons]
        omega

theorem le_foldr_max (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem length_replacerBytes (r : Replacer) (s : GoString) :
    (replacerBytes r s).length ≤ (s.size + 1) * (2 * maxNew r + 1) := by
  apply length_replacerAux
  intro p hp
  simp only [bytePairs, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact le_foldr_max _ _ (List.mem_map.2 ⟨q, hq, rfl⟩)

/-- The bytes of the result, when the bound of `replacerFits` holds. -/
theorem replacerText_data (x : Replacer) (s : GoString) (h : replacerFits (some x) s) :
    (replacerText (some x) s).data.toList = replacerBytes x s :=
  GoString.ofBytes_data (Nat.lt_of_le_of_lt (length_replacerBytes x s) (replacerFits_bound x s h))

private theorem replacerAux_skip (ps : List (List UInt8 × List UInt8)) (old rest : List UInt8) :
    replacerAux ps (old ++ rest) old.length = replacerAux ps rest 0 := by
  induction old with
  | nil => rfl
  | cons c tail ih => exact ih

/-- A matching nonempty first key wins even over longer keys. The next
search starts after that key in the input, never in the replacement. -/
theorem replacerBytes_first (old new s : GoString) (pairs : List (GoString × GoString))
    (tail : List UInt8) (ho : old.size ≠ 0) (hs : s.data.toList = old.data.toList ++ tail) :
    replacerBytes ⟨(old, new) :: pairs⟩ s =
      new.data.toList ++ replacerAux (bytePairs ⟨(old, new) :: pairs⟩) tail 0 := by
  have hn : old.data.toList ≠ [] := by
    intro h
    apply ho
    simpa [GoString.size] using congrArg List.length h
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hn
  have hm : firstMatch (bytePairs ⟨(old, new) :: pairs⟩) (c :: (cs ++ tail)) false =
      some (c :: cs, new.data.toList) := by
    have hp : (c :: cs).isPrefixOf (c :: (cs ++ tail)) = true :=
      List.isPrefixOf_iff_prefix.2 (List.prefix_append (c :: cs) tail)
    simp [firstMatch, bytePairs, hc, hp]
  simp only [replacerBytes, hs, hc, List.cons_append, replacerAux, hm, List.isEmpty_cons,
    Bool.false_eq_true, ite_false, List.length_cons, Nat.add_sub_cancel, replacerAux_skip]

private theorem replacerAux_empty (n l : List UInt8) :
    replacerAux [([], n)] l 0 = (l.flatMap fun b => n ++ [b]) ++ n := by
  induction l with
  | nil => rfl
  | cons c rest ih => simp [replacerAux, firstMatch, ih]

/-- A single empty key inserts the replacement before every byte and at
the end, including inside a UTF-8 sequence. -/
theorem replacerBytes_single_empty (old new s : GoString) (ho : old.size = 0) :
    replacerBytes (replacerOf [old, new]) s =
      (s.data.toList.flatMap fun b => new.data.toList ++ [b]) ++ new.data.toList := by
  have he : old.data.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [GoString.size] using ho)
  simp only [replacerBytes, bytePairs, replacerOf, replPairs, List.map_cons, List.map_nil,
    he, replacerAux_empty]

theorem firstMatch_none (ps : List (List UInt8 × List UInt8)) (l : List UInt8)
    (h : ∀ p ∈ ps, ∀ a b, l ≠ a ++ p.1 ++ b) (b : Bool) : firstMatch ps l b = none := by
  simp only [firstMatch, List.find?_eq_none, Bool.and_eq_true, not_and]
  intro p hp _ hpre
  obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hpre
  exact h p hp [] t (by rw [← ht]; rfl)

/-- With no old string in `l`, `Replace` gives `l` (from byte `k`). -/
theorem replacerAux_none (ps : List (List UInt8 × List UInt8)) (l : List UInt8)
    (h : ∀ p ∈ ps, ∀ a b, l ≠ a ++ p.1 ++ b) (k : Nat) : replacerAux ps l k = l.drop k := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp only [replacerAux, firstMatch_none ps [] h false]; rfl
    | succ k => simp [replacerAux]
  | cons c rest ih =>
    have h' : ∀ p ∈ ps, ∀ a b, rest ≠ a ++ p.1 ++ b := by
      intro p hp a b he
      exact h p hp (c :: a) b (by rw [he]; rfl)
    cases k with
    | succ k => simp only [replacerAux, List.drop_succ_cons]; exact ih h' k
    | zero =>
      simp only [replacerAux, firstMatch_none ps (c :: rest) h false, List.drop_zero]
      rw [ih h' 0, List.drop_zero]

/-- A `Replacer` with no pairs gives `s`. -/
@[simp, go_simp] theorem replacerText_nil (s : GoString) : replacerText (some (replacerOf [])) s = s := by
  simp only [replacerText, replacerBytes]
  rw [replacerAux_none _ _ (by simp [bytePairs, replacerOf, replPairs]) 0, List.drop_zero]
  exact GoString.ofBytes_self s

/-- If no old string of the pairs is in `s`, `Replace` gives `s`. An empty
old string is in each string. A proof can give `go_verify` the fact
`fun x => Strings.replacerText_not_found x s`: `simp` proves the condition
from the facts `contains s old = false`. -/
theorem replacerText_not_found (x : Replacer) (s : GoString)
    (h : ∀ p ∈ x.pairs, contains s p.1 = false) : replacerText (some x) s = s := by
  simp only [replacerText, replacerBytes]
  rw [replacerAux_none _ _ ?_ 0, List.drop_zero]
  · exact GoString.ofBytes_self s
  · intro p hp a b he
    simp only [bytePairs, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := h q hq
    rw [← Bool.not_eq_true, contains_iff] at this
    exact this ⟨a, b, he⟩

/-- A single pair whose old string is not in `s` gives `s`. -/
theorem replacerText_single_not_found (old new s : GoString) (h : contains s old = false) :
    replacerText (some (replacerOf [old, new])) s = s :=
  replacerText_not_found _ s (by simp [replacerOf, replPairs, h])

/-- One pair with a non-empty old string: the parts of `strings.Split`
with the new string between them, as `strings.ReplaceAll` gives. -/
theorem intercalate_splitAux_replacer (o n : List UInt8) (ho : o ≠ []) (l : List UInt8) (k : Nat)
    (cur : List UInt8) :
    n.intercalate (splitAux o l k cur) = cur.reverse ++ replacerAux [(o, n)] l k := by
  have hfm : ∀ l' b, firstMatch [(o, n)] l' b = if o.isPrefixOf l' then some (o, n) else none := by
    intro l' b
    have : o.isEmpty = false := by cases o <;> simp_all
    simp only [firstMatch, List.find?_cons, List.find?_nil, this, Bool.not_false, Bool.or_true, Bool.true_and]
    split <;> simp_all
  induction l generalizing k cur with
  | nil =>
    cases k with
    | zero =>
      have : o.isPrefixOf [] = false := by cases o <;> simp_all
      simp [splitAux, replacerAux, hfm, this]
    | succ k => simp [splitAux, replacerAux]
  | cons c rest ih =>
    cases k with
    | succ k => simp only [splitAux, replacerAux]; exact ih k cur
    | zero =>
      have hne : o.isEmpty = false := by cases o <;> simp_all
      simp only [splitAux, replacerAux, hfm]
      split
      · rename_i hp
        simp only [hne, Bool.false_eq_true, ite_false]
        obtain ⟨y, ys, hR⟩ := List.exists_cons_of_ne_nil
          (List.ne_nil_of_length_pos (length_splitAux o rest (o.length - 1) []).1)
        have hi := ih (o.length - 1) []
        rw [hR] at hi ⊢
        rw [List.intercalate_cons_cons, hi]
        simp
      · rw [ih]; simp

/-- `strings.NewReplacer(old, new).Replace(s)` with a non-empty `old` is
`strings.ReplaceAll(s, old, new)`. -/
theorem replacerText_single (old new s : GoString) (hold : old.size ≠ 0) :
    replacerText (some (replacerOf [old, new])) s = replaceAll s old new := by
  have ho : old.data.toList ≠ [] := by
    intro h; apply hold; simpa [GoString.size] using congrArg List.length h
  have hb : replacerBytes (replacerOf [old, new]) s = replaceBytes s old new (-1) := by
    simp only [replacerBytes, bytePairs, replacerOf, replPairs, List.map_cons, List.map_nil, replaceBytes]
    have hi := intercalate_splitAux_replacer old.data.toList new.data.toList ho s.data.toList 0 []
    simp only [List.reverse_nil, List.nil_append] at hi
    rw [← hi]
    split
    · rename_i hc
      rcases hc with hc | hc
      · subst hc
        have := intercalate_splitNAux old.data.toList s.data.toList 0 [] s.size ho
        rw [splitNAux_eq _ _ _ _ _ (by simp [GoString.size])] at this
        simpa using this
      · exact absurd hc (by decide)
    · simp only [replaceCuts, show (-1 : Int) < 0 by decide, ite_true]
      rw [splitNAux_eq _ _ _ _ _ (by simp [GoString.size])]
  simp only [replacerText, replaceAll, replace, hb]

/-- The arguments of `strings.NewReplacer` are pairs: their number is even. -/
def evenArgs (oldnew : Slice GoString) : Prop := oldnew.size % 2 = 0

@[simp, go_simp] theorem evenArgs_ofList (l : List GoString) (h : l.length < 2 ^ 63) :
    evenArgs (Slice.ofList l h) ↔ l.length % 2 = 0 := by
  simp [evenArgs, Slice.ofList, Slice.size]

@[simp, go_simp] theorem replacerOf_ofList (l : List GoString) (h : l.length < 2 ^ 63) :
    replacerOf (Slice.ofList l h).data.toList = replacerOf l := by
  simp [Slice.ofList]

end Strings

namespace Std

/-- [Go 1.24.11 strings.NewReplacer](https://github.com/golang/go/blob/go1.24.11/src/strings/replace.go#L26-L37).
Status: exact, including the odd argument count panic. -/
def stringsNewReplacer (oldnew : Slice GoString) : GoM (Option Replacer) :=
  if oldnew.size % 2 = 1 then throw (.panic "strings.NewReplacer: odd argument count")
  else pure (some (Strings.replacerOf oldnew.data.toList))

@[go_simp] theorem stringsNewReplacer_odd (oldnew : Slice GoString) (h : ¬ Strings.evenArgs oldnew) :
    stringsNewReplacer oldnew = .error (.panic "strings.NewReplacer: odd argument count") := by
  unfold Strings.evenArgs at h
  have ho : oldnew.size % 2 = 1 := by omega
  simp [stringsNewReplacer, ho]
  rfl

@[spec] theorem stringsNewReplacer_spec (oldnew : Slice GoString) :
    ⦃ Strings.evenArgs oldnew ⦄ stringsNewReplacer oldnew
    ⦃ fun r => r = some (Strings.replacerOf oldnew.data.toList) ⦄ := by
  vcgen [stringsNewReplacer]
  all_goals simp_all [Strings.evenArgs]

/-- [Go 1.24.11 Replacer.Replace](https://github.com/golang/go/blob/go1.24.11/src/strings/replace.go#L94-L98).
Status: exact for representable output. Nil receivers panic. The model
also panics at 2^63 output bytes, outside the allocation assumption. -/
def replacerReplace (r : Option Replacer) (s : GoString) : GoM GoString :=
  match r with
  | none => throw (.panic "invalid memory address or nil pointer dereference")
  | some x =>
    if h : (Strings.replacerBytes x s).length < 2 ^ 63 then pure ⟨(Strings.replacerBytes x s).toArray, by simpa using h⟩
    else throw (.panic "strings: Replace output too long")

theorem replacer_mk (x : Replacer) (s : GoString) (h : (Strings.replacerBytes x s).length < 2 ^ 63) :
    (⟨(Strings.replacerBytes x s).toArray, by simpa using h⟩ : GoString) = Strings.replacerText (some x) s := by
  apply GoString.ext'
  simp only [Strings.replacerText, GoString.ofBytes_data h]

@[go_simp] theorem replacerReplace_nil (s : GoString) :
    replacerReplace none s = .error (.panic "invalid memory address or nil pointer dereference") := rfl

/-- The exact success condition depends on the actual output length.
This also covers inputs where the longest replacement is never used and
the conservative `replacerFits` bound is too large. -/
theorem replacerReplace_ok_iff (x : Replacer) (s out : GoString) :
    replacerReplace (some x) s = .ok out ↔ out.data.toList = Strings.replacerBytes x s := by
  unfold replacerReplace
  dsimp only
  split
  · constructor
    · intro h
      cases h
      simp
    · intro h
      apply congrArg Except.ok
      apply GoString.ext'
      simp [h]
  · rename_i h
    constructor
    · intro he
      cases he
    · intro he
      apply False.elim
      apply h
      rw [← he, Array.length_toList]
      exact out.size_lt

@[spec] theorem replacerReplace_spec (r : Option Replacer) (s : GoString) :
    ⦃ Strings.replacerFits r s ⦄ replacerReplace r s ⦃ fun out => out = Strings.replacerText r s ⦄ := by
  cases r with
  | none => vcgen [replacerReplace]; all_goals simp_all [Strings.replacerFits]
  | some x =>
    have hl := Strings.length_replacerBytes x s
    vcgen [replacerReplace]
    · exact replacer_mk x s ‹_›
    · have := Strings.replacerFits_bound x s ‹_›
      simp only [GoString.size] at *; omega

end Std

end Go2Lean
