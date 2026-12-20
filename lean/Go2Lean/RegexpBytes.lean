/-
The byte-returning regexp searches (#541). Status: exact extraction for
the matches of Go2Lean.Regexp, assuming supported syntax and enough fuel.

Go returns views into the input. Several captures, including the whole
match, can overlap. Translate only observations that cannot see writes
through the input or any of the views. A shallow copy of an outer slice
still shares all its byte slices. Capacity and nil tests are unsupported:
a nil and an empty slice have the same representation. Find therefore
cannot distinguish an empty match from no match. FindSubmatch retains
that distinction in its outer length, but its unmatched groups and
participating empty groups both have zero bytes. Use the index methods
to distinguish those cases.
-/
import Go2Lean.Regexp

open Std.WP

namespace Go2Lean.Re

/-- The original bytes of a participating capture. A match of the
replacement rune on malformed UTF-8 still returns the malformed bytes. -/
def byteGroup (b : Slice UInt8) (c : Caps) (i : Nat) : Slice UInt8 :=
  match span c i with
  | none => default
  | some (lo, hi) =>
    ⟨b.data.extract lo hi, by have := b.size_lt; rw [Array.size_extract]; omega⟩

theorem byteGroup_data (b : Slice UInt8) (c : Caps) (i : Nat) :
    (byteGroup b c i).data = match span c i with
      | some (lo, hi) => b.data.extract lo hi
      | none => #[] := by
  unfold byteGroup
  cases span c i <;> rfl

theorem byteGroup_size (b : Slice UInt8) (c : Caps) (i : Nat) :
    (byteGroup b c i).size ≤ b.size := by
  unfold Slice.size
  rw [byteGroup_data]
  split <;> simp [Array.size_extract] <;> omega

/-- Group zero is the whole match. Preserve slots for groups that did
not participate, including trailing groups omitted from Go's offsets. -/
def byteRow (r : Regexp) (b : Slice UInt8) (c : Caps) : Slice (Slice UInt8) :=
  Slice.ofList ((List.range (r.ncap + 1)).map (byteGroup b c))
    (by rw [List.length_map, List.length_range]; have := r.ncap_lt; omega)

@[simp] theorem byteRow_size (r : Regexp) (b : Slice UInt8) (c : Caps) :
    (byteRow r b c).size = r.ncap + 1 := by
  simp [byteRow, Slice.ofList, Slice.size]

theorem byteRow_get (r : Regexp) (b : Slice UInt8) (c : Caps) (i : Nat) :
    (byteRow r b c).data[i]? =
      if i ≤ r.ncap then some (byteGroup b c i) else none := by
  simp only [byteRow, Slice.ofList, List.getElem?_toArray, List.getElem?_map]
  split
  · rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_range]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- [Go 1.24.11, regexp/regexp.go:769–814](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L769-L814).
Only delivered matches consume the limit. Skipped adjacent empty matches
do not consume a slot. -/
theorem allMatches_length_le (r : Regexp) (b : Array UInt8) (limit : Nat) :
    (allMatches r b limit).length ≤ limit := by
  have aux (fuel pos : Nat) (prev : Option Nat) (count : Nat) :
      (allMatches.go r b limit fuel pos prev count).length ≤ limit - count := by
    induction fuel generalizing pos prev count with
    | zero => simp [allMatches.go]
    | succ fuel ih =>
      rw [allMatches.go]
      split
      · simp
      · rename_i h
        simp at h
        cases search r b pos with
        | none => simp
        | some c =>
          dsimp only
          repeat' split
          all_goals first
            | exact ih _ _ _
            | (rw [List.length_cons]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih _ _ _) (by omega)))
  simpa [allMatches] using aux (b.size + 3) 0 none 0

end Go2Lean.Re

namespace Go2Lean.Std

/-- [Go 1.24.11 Find](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L818-L825).
Group zero of the leftmost match, or the empty slice on failure. -/
def regexpFind (re : Option Regexp) (b : Slice UInt8) : GoM (Slice UInt8) := do
  let r ← reOrPanic re
  return ((Re.search r b.data 0).map (fun c => Re.byteGroup b c 0)).getD default

@[spec] theorem regexpFind_spec (re : Option Regexp) (b : Slice UInt8) :
    ⦃ re ≠ none ⦄ regexpFind re b
    ⦃ fun out => out.size ≤ b.size ∧ ∀ r, re = some r →
        out.data = match (Re.search r b.data 0).bind (fun c => Re.span c 0) with
        | some (lo, hi) => b.data.extract lo hi
        | none => #[] ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp h
  refine ⟨_, rfl, ?_⟩
  simp only [Option.some.injEq, forall_eq']
  cases Re.search r b.data 0 with
  | none => simp; rfl
  | some c =>
    refine ⟨Re.byteGroup_size b c 0, ?_⟩
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    rw [Re.byteGroup_data]

/-- [Go 1.24.11 FindSubmatch](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L883-L896).
On success the outer slice always includes a slot for the whole match,
even when that match is empty. -/
def regexpFindSubmatch (re : Option Regexp) (b : Slice UInt8) : GoM (Slice (Slice UInt8)) := do
  let r ← reOrPanic re
  return ((Re.search r b.data 0).map (Re.byteRow r b)).getD default

@[spec] theorem regexpFindSubmatch_spec (re : Option Regexp) (b : Slice UInt8) :
    ⦃ re ≠ none ⦄ regexpFindSubmatch re b
    ⦃ fun out => ∀ r, re = some r →
        match Re.search r b.data 0 with
        | none => out = default
        | some c => out.size = r.ncap + 1 ∧
          out.data.toList = (List.range (r.ncap + 1)).map (Re.byteGroup b c) ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp h
  refine ⟨_, rfl, ?_⟩
  simp only [Option.some.injEq, forall_eq']
  cases Re.search r b.data 0 <;> simp [Re.byteRow, Slice.ofList, Slice.size]

/-- Go computes len(b)+1 in a signed int for a negative limit. A wrapped
negative value, like a zero limit, never enters the allMatches loop. -/
def byteMatchLimit (b : Slice UInt8) (n : Int64) : Nat :=
  (if n < 0 then b.len + 1 else n).toInt.toNat

@[simp] theorem byteMatchLimit_zero (b : Slice UInt8) : byteMatchLimit b 0 = 0 := by
  simp [byteMatchLimit]

theorem byteMatchLimit_nonneg (b : Slice UInt8) (n : Int64) (h : 0 ≤ n.toInt) :
    byteMatchLimit b n = n.toInt.toNat := by
  have hn : ¬ n < 0 := by simp [Int64.lt_iff_toInt_lt]; omega
  simp only [byteMatchLimit, hn, ↓reduceIte]

theorem byteMatchLimit_negative (b : Slice UInt8) (n : Int64) (h : n < 0)
    (hsize : b.size + 1 < 2^63) : byteMatchLimit b n = b.size + 1 := by
  have hadd : (b.len + 1).toInt = b.len.toInt + 1 := by
    rw [Int64.toInt_add]
    have hlen := Slice.toInt_len b
    have h1 : (1 : Int64).toInt = 1 := rfl
    exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [byteMatchLimit, h, ↓reduceIte, hadd, Slice.toInt_len]
  omega

theorem byteMatchLimit_lt (b : Slice UInt8) (n : Int64) : byteMatchLimit b n < 2^63 := by
  unfold byteMatchLimit
  generalize (if n < 0 then b.len + 1 else n) = m
  have := m.toInt_lt
  omega

/-- Both byte FindAll methods consume the same matches, without truncating
the result or decoding it as UTF-8. Zero iterations never dereference re. -/
private def byteResults {α : Type} (re : Option Regexp) (b : Slice UInt8) (n : Int64)
    (f : Regexp → Re.Caps → α) : GoM (Slice α) :=
  match re with
  | none =>
    if byteMatchLimit b n = 0 then pure default
    else throw (.panic "invalid memory address or nil pointer dereference")
  | some r =>
    pure (Slice.ofList ((Re.allMatches r b.data (byteMatchLimit b n)).map (f r))
      (by rw [List.length_map]; exact Nat.lt_of_le_of_lt (Re.allMatches_length_le ..) (byteMatchLimit_lt ..)))

private theorem byteResults_spec {α : Type} (re : Option Regexp) (b : Slice UInt8) (n : Int64)
    (f : Regexp → Re.Caps → α) :
    ⦃ re ≠ none ∨ byteMatchLimit b n = 0 ⦄ byteResults re b n f
    ⦃ fun xs => xs.size ≤ byteMatchLimit b n ∧ ∀ r, re = some r →
      xs.data.toList = (Re.allMatches r b.data (byteMatchLimit b n)).map (f r) ⦄ := by
  apply triple_of
  intro h
  cases re with
  | none =>
    have hz := h.resolve_left (by simp)
    simp only [byteResults, hz, ↓reduceIte]
    exact ⟨_, rfl, Nat.zero_le _, by simp⟩
  | some r =>
    unfold byteResults
    refine ⟨_, rfl, ?_⟩
    simp [Slice.ofList, Slice.size, Re.allMatches_length_le]

/-- [Go 1.24.11 FindAll](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1077-L1089).
Whole matches, ordered by their byte offsets. -/
def regexpFindAll (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    GoM (Slice (Slice UInt8)) :=
  byteResults re b n (fun _ c => Re.byteGroup b c 0)

@[spec] theorem regexpFindAll_spec (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    ⦃ re ≠ none ∨ byteMatchLimit b n = 0 ⦄ regexpFindAll re b n
    ⦃ fun xs => xs.size ≤ byteMatchLimit b n ∧ ∀ r, re = some r →
      xs.data.toList = (Re.allMatches r b.data (byteMatchLimit b n)).map
        (fun c => Re.byteGroup b c 0) ⦄ :=
  byteResults_spec re b n _

/-- [Go 1.24.11 FindAllSubmatch](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1149-L1167).
Each row has group zero, then all captures in opening-parenthesis order. -/
def regexpFindAllSubmatch (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    GoM (Slice (Slice (Slice UInt8))) :=
  byteResults re b n (fun r => Re.byteRow r b)

@[spec] theorem regexpFindAllSubmatch_spec (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    ⦃ re ≠ none ∨ byteMatchLimit b n = 0 ⦄ regexpFindAllSubmatch re b n
    ⦃ fun xs => xs.size ≤ byteMatchLimit b n ∧ ∀ r, re = some r →
      xs.data.toList = (Re.allMatches r b.data (byteMatchLimit b n)).map (Re.byteRow r b) ⦄ :=
  byteResults_spec re b n _

theorem regexpFind_nil (b : Slice UInt8) :
    regexpFind none b = .error (.panic "invalid memory address or nil pointer dereference") := rfl

theorem regexpFindSubmatch_nil (b : Slice UInt8) :
    regexpFindSubmatch none b = .error (.panic "invalid memory address or nil pointer dereference") := rfl

theorem regexpFindAll_nil (b : Slice UInt8) (n : Int64) :
    regexpFindAll none b n =
      if byteMatchLimit b n = 0 then .ok default
      else .error (.panic "invalid memory address or nil pointer dereference") := rfl

theorem regexpFindAllSubmatch_nil (b : Slice UInt8) (n : Int64) :
    regexpFindAllSubmatch none b n =
      if byteMatchLimit b n = 0 then .ok default
      else .error (.panic "invalid memory address or nil pointer dereference") := rfl

/-- Every matching row preserves all capture slots. Its first slot agrees
with the corresponding whole match, including zero-width matches. -/
theorem regexpFindAllSubmatch_rows (r : Regexp) (b : Slice UInt8) (n : Int64)
    (rows : Slice (Slice (Slice UInt8))) (whole : Slice (Slice UInt8))
    (hr : regexpFindAllSubmatch (some r) b n = .ok rows)
    (hw : regexpFindAll (some r) b n = .ok whole) :
    (∀ row ∈ rows.data.toList, row.size = r.ncap + 1) ∧
    rows.data.toList.map (fun row => row.data[0]?) = whole.data.toList.map some := by
  simp only [regexpFindAllSubmatch, regexpFindAll, byteResults, pure, Except.pure,
    Except.ok.injEq] at hr hw
  subst rows whole
  simp only [Slice.ofList, List.toList_toArray, List.map_map, Function.comp_def, Re.byteRow_get,
    Nat.zero_le, ↓reduceIte]
  simp

end Go2Lean.Std
