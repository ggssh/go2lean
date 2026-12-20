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
