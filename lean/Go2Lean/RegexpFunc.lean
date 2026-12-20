/-
Callback replacement for Go regular expressions (#457). The matcher has
the syntax and fuel limits described in Go2Lean.Regexp. Status: exact given
the matches of that model and a total, pure callback whose output fits.
-/
import Go2Lean.Regexp
import Go2Lean.Funcs

open Std.WP

namespace Go2Lean.Re

/-- Go passes the whole match, including the original bytes of malformed
UTF-8. Callback results are literal bytes, even when they contain '$'. -/
def replacementBytes (src : Array UInt8) (f : GoString → GoM GoString) (c : Caps) : GoM B := do
  let p := (span c 0).getD (0, 0)
  let v ← f (sub src p.1 p.2)
  pure v.data.toList

/-- The matching loop of [Go 1.24.11, regexp/regexp.go:603–666](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L603-L666).
Skip empty matches adjacent to the previous match. Propagate the first
callback error and advance by at least a rune, or one past the end. -/
def replaceAllM (r : Regexp) (src : Array UInt8) (f : Caps → GoM B) : Nat → Nat → Nat → GoM B
  | 0, lastEnd, _ => pure (src.extract lastEnd src.size).toList
  | fuel + 1, lastEnd, pos => do
    if src.size < pos then return (src.extract lastEnd src.size).toList
    let some c := search r src pos | return (src.extract lastEnd src.size).toList
    let (a, b) := (span c 0).getD (0, 0)
    let copied := (src.extract lastEnd a).toList
    let repl ← if lastEnd < b || a == 0 then f c else pure []
    let width := if pos < src.size then (runeAt src pos).2 else 0
    let next := if b < pos + width then pos + width else if b < pos + 1 then pos + 1 else b
    let rest ← replaceAllM r src f fuel b next
    pure (copied ++ repl ++ rest)

/-- The monadic loop gives exactly the same bytes as literal replacement
with a separate replacement for each capture. -/
theorem replaceAllM_eq (r : Regexp) (src : Array UInt8) (f : Caps → GoM B)
    (g : Caps → B) (h : ∀ c, f c = pure (g c)) (fuel lastEnd pos : Nat) :
    replaceAllM r src f fuel lastEnd pos = pure (replaceAll.go r src g fuel lastEnd pos) := by
  induction fuel generalizing lastEnd pos with
  | zero => rfl
  | succ fuel ih =>
    rw [replaceAllM, replaceAll.go]
    split
    · rfl
    · cases search r src pos with
      | none => rfl
      | some c =>
        cases hp : (span c 0).getD (0, 0) with
        | mk a b =>
          simp only [hp, h, ih]
          split <;> rfl

/-- Reference result of replacement using each successful callback value. -/
def callbackBytes (r : Regexp) (src : GoString) (f : GoString → GoM GoString) : B :=
  replaceAll r src.data fun c =>
    let p := (span c 0).getD (0, 0)
    (GoM.valueD (f (sub src.data p.1 p.2)) default).data.toList


/-! ### Bounds for callback replacement

Both matchers advance monotonically and preserve the two slots for
the whole match. This lets us charge copied bytes to disjoint source
intervals, independently of the number of search steps. -/

private def EndsAfter (start : Nat) (v : Option (Nat × Caps)) : Prop :=
  ∀ p, v = some p → start ≤ p.1 ∧ 1 < p.2.size

private theorem noEnd (s : Nat) : EndsAfter s none := by simp [EndsAfter]

private theorem firstEnd {s : Nat} {a : Option (Nat × Caps)} {b : Unit → Option (Nat × Caps)}
    (ha : EndsAfter s a) (hb : EndsAfter s (b ())) : EndsAfter s (first a b) := by
  cases a <;> assumption

private theorem runEnd (src : Array UInt8) (s fuel : Nat) (r : Re) (i : Nat) (c : Caps)
    (k : Nat → Caps → Option (Nat × Caps)) (hi : s ≤ i) (hc : 1 < c.size)
    (hk : ∀ j, s ≤ j → ∀ d, 1 < d.size → EndsAfter s (k j d)) :
    EndsAfter s (run src fuel r i c k) := by
  induction fuel generalizing r i c k with
  | zero => exact noEnd _
  | succ fuel ih =>
    cases r <;> rw [run] <;> try dsimp only
    all_goals
      repeat' first
        | exact noEnd _
        | exact hk _ (by omega) _ (by simp [Array.set!, *])
        | apply firstEnd
        | exact ih _ _ _ _ (by omega) (by simp [*]) hk
        | apply ih _ _ _ _ (by omega) (by simp [Array.set!, *]); intro j hj d hd; try dsimp only
        | split

private def Ordered (lo : Nat) (v : Option Caps) : Prop :=
  ∀ c, v = some c → lo ≤ ((span c 0).getD (0, 0)).1 ∧ ((span c 0).getD (0, 0)).1 ≤ ((span c 0).getD (0, 0)).2

private theorem noSpan {lo : Nat} : Ordered lo none := by simp [Ordered]

private theorem savedSpan {lo : Nat} (s i : Nat) (c : Caps) (hs : lo ≤ s)
    (h : s ≤ i ∧ 1 < c.size) :
    Ordered lo (some ((c.set! 0 (some s)).set! 1 (some i))) := by
  simp [Ordered, span, Array.set!, h.2, show 0 < c.size by omega, h.1, hs]

private theorem identityEnd (src : Array UInt8) (fuel : Nat) (r : Re) (i : Nat) (c : Caps) (hc : 1 < c.size) :
    EndsAfter i (run src fuel r i c fun j d => some (j, d)) := by
  apply runEnd _ _ _ _ _ _ _ (Nat.le_refl _) hc
  simp [EndsAfter]; grind

private theorem defaultOrdered (r : Regexp) (src : Array UInt8) (fuel : Nat) (blank : Caps)
    (n s lo : Nat) (hs : lo ≤ s) (hc : 1 < blank.size) : Ordered lo (search.go r src fuel blank n s) := by
  induction n generalizing s with
  | zero => exact noSpan
  | succ n ih =>
    rw [search.go]
    split
    · exact noSpan
    split
    · rename_i e c he
      exact savedSpan s e c hs (identityEnd src fuel r.prog s blank hc _ he)
    · split
      · apply ih; omega
      · exact noSpan

-- Every pending job and the best match so far must satisfy the same
-- invariant as a successful return from the continuation-based matcher.
private theorem longestOrdered (src : Array UInt8) (entry : Nat) (code : Array Longest.Inst)
    (blank : Caps) (fuel s : Nat) (jobs : List (Nat × Nat × Caps)) (seen : Std.HashSet Nat)
    (best : Option (Nat × Caps)) (lo : Nat) (hc : 1 < blank.size) (hs : lo ≤ s)
    (hb : EndsAfter s best) (hj : ∀ j ∈ jobs, s ≤ j.2.1 ∧ 1 < j.2.2.size) :
    Ordered lo (Longest.search.go src entry code blank fuel s jobs seen best) := by
  induction fuel generalizing s jobs seen best with
  | zero => exact noSpan
  | succ fuel ih =>
    cases jobs with
    | nil =>
      cases best with
      | some p =>
        obtain ⟨i, c⟩ := p
        rw [Longest.search.go]
        exact savedSpan s i c hs (hb _ rfl)
      | none =>
        rw [Longest.search.go]
        split
        · apply ih _ _ _ _ (by omega) (noEnd _)
          simp [hc]
        · exact noSpan
    | cons j jobs =>
      obtain ⟨pc, i, c⟩ := j
      have hi : s ≤ i ∧ 1 < c.size := hj _ (.head _)
      have ht : ∀ j ∈ jobs, s ≤ j.2.1 ∧ 1 < j.2.2.size := fun j h => hj j (.tail _ h)
      rw [Longest.search.go]
      dsimp only
      split
      · apply ih <;> assumption
      split
      · split
        · exact savedSpan s i c hs hi
        · apply ih _ _ _ _ hs _ ht
          cases best with
          | some p =>
            obtain ⟨j, prev⟩ := p
            unfold Longest.record
            dsimp only
            split
            · simp [EndsAfter, hi.1, hi.2]
            · exact hb
          | none => simp [Longest.record, EndsAfter, hi.1, hi.2]
      · apply ih _ _ _ _ hs hb
        simp only [List.forall_mem_cons, Array.set!, Array.size_setIfInBounds]; exact ⟨hi, ht⟩
      · apply ih _ _ _ _ hs hb
        simp only [List.forall_mem_cons]; exact ⟨hi, hi, ht⟩
      · split
        · rename_i x next _ _ j d he
          have h := identityEnd src 1 x i c hi.2 _ he
          apply ih _ _ _ _ hs hb
          simp only [List.forall_mem_cons]; exact ⟨⟨Nat.le_trans hi.1 h.1, h.2⟩, ht⟩
        · apply ih _ _ _ _ hs hb ht

private theorem searchOrdered (r : Regexp) (src : Array UInt8) (s : Nat) :
    Ordered s (search r src s) := by
  unfold search
  split
  · unfold Longest.search
    split
    · exact noSpan
    · apply longestOrdered _ _ _ _ _ _ _ _ _ _ (by simp; omega) (Nat.le_refl _) (noEnd _)
      simp; omega
  · apply defaultOrdered _ _ _ _ _ _ _ (Nat.le_refl _); simp; omega

-- The suffix from last contains every remaining byte that might be
-- copied, and each step consumes at least one possible search position.
private theorem replacementBound (r : Regexp) (src : Array UInt8) (f : Caps → B)
    (m : Nat) (h : ∀ c, (f c).length ≤ m) (fuel last pos : Nat) (hl : last ≤ pos) :
    (replaceAll.go r src f fuel last pos).length ≤
      (src.size - last) + (src.size + 1 - pos) * m := by
  induction fuel generalizing last pos with
  | zero => simp [replaceAll.go]
  | succ fuel ih =>
    rw [replaceAll.go]
    split
    · simp
    split
    · simp
    · rename_i c he
      have ho := searchOrdered r src pos c he
      cases hp : (span c 0).getD (0, 0) with
      | mk a b =>
        rw [hp] at ho
        change pos ≤ a ∧ a ≤ b at ho
        simp only [List.length_append, Array.length_toList, Array.size_extract]
        generalize hn : (if b < _ then _ else _) = next
        have hn' : b ≤ next ∧ pos < next := by
          repeat' first | omega | split at hn
        have hrest := ih b next hn'.1
        have hcount : (src.size + 1 - next) * m + m ≤ (src.size + 1 - pos) * m := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right m (by omega)
        have := h c
        split <;> first | omega | (simp only [List.length_nil]; omega)

/-- At most one callback per byte position including the end, even when
the pattern matches empty strings. Unmatched bytes are copied at most once. -/
theorem callbackBytes_length (r : Regexp) (src : GoString) (f : GoString → GoM GoString)
    (m : Nat) (hf : ∀ s, (GoM.valueD (f s) default).size ≤ m) :
    (callbackBytes r src f).length ≤ src.size + (src.size + 1) * m := by
  apply replacementBound _ _ _ _ _ _ _ _ (Nat.le_refl 0)
  intro c
  rw [Array.length_toList]
  exact hf _

/-- A constant replacement, including one containing a literal dollar
sign, needs only a size check on the source and the replacement. -/
theorem callbackBytes_const_fit (r : Regexp) (src repl : GoString)
    (h : src.size + (src.size + 1) * repl.size < 2 ^ 63) :
    (callbackBytes r src (fun _ => pure repl)).length < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (callbackBytes_length r src _ repl.size (fun _ => Nat.le_refl _)) h

/-- A sufficient bound when every callback result has at most `m` bytes. -/
theorem callbackBytes_fit (r : Regexp) (src : GoString) (f : GoString → GoM GoString)
    (m : Nat) (hf : ∀ s, (GoM.valueD (f s) default).size ≤ m)
    (h : (src.size + 3) * (src.size + m) + src.size < 2 ^ 63) :
    (callbackBytes r src f).length < 2 ^ 63 := by
  apply Nat.lt_of_le_of_lt _ h
  apply replaceAll_length
  intro c
  rw [Array.length_toList]
  exact hf _

end Go2Lean.Re

namespace Go2Lean.Std

/-- [Go 1.24.11, regexp/regexp.go:596–601](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L596-L601).
Go `re.ReplaceAllStringFunc(src, f)`. -/
def regexpReplaceAllStringFunc (re : Option Regexp) (src : GoString)
    (f : GoString → GoM GoString) : GoM GoString := do
  let r ← reOrPanic re
  let bs ← Re.replaceAllM r src.data (Re.replacementBytes src.data f) (src.data.size + 3) 0 0
  checkedReplacement bs

@[spec] theorem regexpReplaceAllStringFunc_spec (re : Option Regexp) (src : GoString)
    (f : GoString → GoM GoString) :
    ⦃ re ≠ none ∧ (∀ s, (f s).Returns) ∧
      (∀ r, re = some r → (Re.callbackBytes r src f).length < 2 ^ 63) ⦄
    regexpReplaceAllStringFunc re src f
    ⦃ fun out => ∀ r, re = some r → out.data.toList = Re.callbackBytes r src f ⦄ := by
  apply triple_of
  rintro ⟨hne, hf, hlen⟩
  cases re with
  | none => exact absurd rfl hne
  | some r =>
    have fit := hlen r rfl
    have h : Re.replaceAllM r src.data (Re.replacementBytes src.data f) (src.data.size + 3) 0 0 =
        pure (Re.callbackBytes r src f) := by
      unfold Re.callbackBytes Re.replaceAll
      apply Re.replaceAllM_eq
      intro c
      let p := (Re.span c 0).getD (0, 0)
      obtain ⟨v, hv⟩ := hf (Re.sub src.data p.1 p.2)
      simp only [Re.replacementBytes, p] at *
      rw [hv]
      rfl
    refine ⟨GoString.ofBytes (Re.callbackBytes r src f), ?_, ?_⟩
    · simp only [regexpReplaceAllStringFunc, reOrPanic, pure_bind, h, (checkedReplacement_ok _ fit).1]
    · intro _ hr
      cases hr
      exact GoString.ofBytes_data fit

end Go2Lean.Std
