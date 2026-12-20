/-
Proofs of the contracts of package progress.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.progress.progress_gen

open Go2Lean Std.WP

namespace examples.progress

theorem parseInt64.correct : parseInt64.spec := by
  intro s
  go_verify [parseInt64]
go_spec parseInt64.correct

theorem Progress.parts'.correct : Progress.parts'.spec := by
  intro «in»
  go_verify [Progress.parts']
go_spec Progress.parts'.correct

-- Evaluate the split and the conversion together on "2/3" and "4/3".
-- Other inputs need only the bound on the number of parts.
theorem Progress.N.correct : Progress.N.spec := by
  intro s
  by_cases h : s = GoString.ofList [50, 47, 51]
  · subst s
    exact Std.triple_of fun _ => ⟨2, rfl, by simp [go_simp]⟩
  by_cases j : s = GoString.ofList [52, 47, 51]
  · subst s
    exact Std.triple_of fun _ => ⟨4, rfl, by simp [go_simp]⟩
  go_verify [Progress.N]
go_spec Progress.N.correct

theorem Progress.M.correct : Progress.M.spec := by
  intro s
  by_cases h : s = GoString.ofList [50, 47, 51]
  · subst s
    exact Std.triple_of fun _ => ⟨3, rfl, by simp [go_simp]⟩
  by_cases j : s = GoString.ofList [52, 47, 51]
  · subst s
    exact Std.triple_of fun _ => ⟨3, rfl, by simp [go_simp]⟩
  go_verify [Progress.M]
go_spec Progress.M.correct

theorem Progress.IsValid.correct : Progress.IsValid.spec := by
  intro «in»
  go_verify [Progress.IsValid]
go_spec Progress.IsValid.correct

theorem ParseProgress.correct : ParseProgress.spec := by
  intro s
  go_verify [ParseProgress]
go_spec ParseProgress.correct

/-- The index of ":" is at most the length (`Strings.indexGo_spec`). -/
theorem RecoverIndexFromNodeName.correct : RecoverIndexFromNodeName.spec := by
  intro name
  have := Strings.indexGo_spec name (GoString.ofList [58])
  go_verify [RecoverIndexFromNodeName]
go_spec RecoverIndexFromNodeName.correct

/-! ## Issue #114

Before issue #114, `go_verify` stopped on this goal, and on the goal of
`NewProgress`, with "maximum recursion depth has been reached", and did not
show them. A step of
`go_verify` tried `assumption`, which compared a bound of an `Int64`
hypothesis with the goal and unfolded `Int64.toInt`. Now `go_verify` shows
each goal that it cannot prove. `#guard_msgs` checks the message: the
error and the goal. -/

-- The goal of `RecoverIndexFromNodeName` without the fact of
-- `Strings.indexGo_spec`: the proof above adds it.
/--
error: go_verify could not prove this condition. Write its proof by hand in the proof file, or correct the contract or the code.
case vc4
name : GoString
a✝⁴ :
  ((Strings.indexGo name (GoString.ofList [40] RecoverIndexFromNodeName._proof_1)).toInt < 0 ∨
      (Strings.indexGo name (GoString.ofList [58] RecoverIndexFromNodeName._proof_2)).toInt < 0) ∨
    (Strings.indexGo name (GoString.ofList [40] RecoverIndexFromNodeName._proof_1)).toInt <
      (Strings.indexGo name (GoString.ofList [58] RecoverIndexFromNodeName._proof_2)).toInt
a✝³ a✝² : Int64
a✝¹ :
  a✝³.toInt = (Strings.indexGo name (GoString.ofList [40] RecoverIndexFromNodeName._proof_1)).toInt ∧
    Strings.IsFirstIndex name.data.toList [40] a✝³.toInt
a✝ :
  a✝².toInt = (Strings.indexGo name (GoString.ofList [58] RecoverIndexFromNodeName._proof_2)).toInt ∧
    Strings.IsFirstIndex name.data.toList [58] a✝².toInt
hbound✝³ : name.data.size < 2 ^ 63
hbound✝² : -2 ^ 63 ≤ a✝³.toInt
hbound✝¹ : a✝³.toInt < 2 ^ 63
hbound✝ : -2 ^ 63 ≤ a✝².toInt
hbound : a✝².toInt < 2 ^ 63
h✝ : ¬(a✝³.toInt < 0 ∨ a✝².toInt < 0)
⊢ a✝².toInt ≤ ↑name.data.size
-/
#guard_msgs (error) in
example : RecoverIndexFromNodeName.spec := by
  intro name
  go_verify [RecoverIndexFromNodeName]

/-! ## Issue #125

`go_verify` proves `NewProgress`: the model knows the text of
`fmt.Sprintf("%v/%v", n, m)`, so it knows that the text has at most 47
bytes, and `ParseProgress` gets a string that is short enough. Before #125
the text was `opaque`, and a `#guard_msgs` check showed the goal that no
proof could close. -/

theorem NewProgress.correct : NewProgress.spec := by
  intro n m
  go_verify [NewProgress]
go_spec NewProgress.correct

/-- The text itself: `strconv.Itoa(n) + "/" + strconv.Itoa(m)`. -/
theorem NewProgress.text (n m : Int64) :
    sprintfText (GoString.ofList [37, 118, 47, 37, 118] (by decide)) [fmtArg "int64" n, fmtArg "int64" m] =
      GoString.append (GoString.append (Strconv.itoa n) (GoString.ofList [47] (by decide))) (Strconv.itoa m) := by
  have h1 := Fmt.length_valueText (a := .int "" n) rfl
  have h2 := Fmt.length_valueText (a := .int "" m) rfl
  simp only [Fmt.maxLen, Fmt.intBytes_eq_itoa] at h1 h2
  apply GoString.ext'
  rw [sprintfText_data (l := Fmt.intBytes n ++ 47 :: Fmt.intBytes m)]
  · have e1 : (GoString.ofBytes ((Strconv.itoa n).data.toList ++ [47])).data.toList =
        (Strconv.itoa n).data.toList ++ [47] := GoString.ofBytes_data (by simp at h1 ⊢; omega)
    simp only [GoString.append, GoString.ofList, e1, Fmt.intBytes_eq_itoa]
    rw [GoString.ofBytes_data] <;> simp at h1 h2 ⊢ <;> omega
  · simp [Fmt.fmtBytes, Fmt.verbText, Fmt.valueText, GoString.ofList]
  · simp only [List.length_append, List.length_cons, Fmt.intBytes_eq_itoa]; omega

/-! ## generateNodeName (issues #116 and #125)

The text of `fmt.Sprintf("%s(%d:%v)", name, index, clean)` is the bytes of
`name`, "(", `strconv.Itoa(index)`, ":", `clean` and ")". With no "(" and
no ":" in `name`, `RecoverIndexFromNodeName` finds the "(" and the ":"
that `fmt.Sprintf` wrote, and `strconv.Atoi` of the digits between them
gives `index`, so `GenerateNodeName` does not panic. -/

/-- The first `b` is after `pre` when `pre` has no `b`. -/
theorem indexFrom_single (b : UInt8) (pre rest : List UInt8) (i : Nat) (h : b ∉ pre) :
    Strings.indexFrom [b] (pre ++ b :: rest) i = some (i + pre.length) := by
  induction pre generalizing i with
  | nil => simp [Strings.indexFrom, List.isPrefixOf]
  | cons c pre ih =>
    simp only [List.mem_cons, not_or] at h
    have hp : ¬ ([b].isPrefixOf (c :: (pre ++ b :: rest)) = true) := by
      simp [List.isPrefixOf, h.1]
    simp only [List.cons_append, Strings.indexFrom, hp, ite_false, Bool.false_eq_true]
    rw [ih _ h.2]
    simp only [List.length_cons, Option.some.injEq]
    omega

/-- `strings.Index(s, string(b))` is the length of `pre`. -/
theorem indexGo_single (s : GoString) (b : UInt8) (pre rest : List UInt8) (h : b ∉ pre)
    (hs : s.data.toList = pre ++ b :: rest) (hb : [b].length < 2 ^ 63) :
    (Strings.indexGo s (GoString.ofList [b] hb)).toInt = pre.length := by
  have hl := congrArg List.length hs
  have := s.size_lt
  simp only [Array.length_toList, List.length_append, List.length_cons] at hl
  simp only [Strings.indexGo, Strings.index, GoString.ofList, List.toList_toArray, hs,
    indexFrom_single b pre rest 0 h, Nat.zero_add]
  rw [Int64.toInt_ofNat']
  exact Int.bmod_eq_of_le (by omega) (by simp only [Int64.size]; omega)

/-- A string that does not contain `string(b)` has no byte `b`. -/
theorem not_mem_of_contains (s : GoString) (b : UInt8) (hb : [b].length < 2 ^ 63)
    (h : Strings.contains s (GoString.ofList [b] hb) = false) : b ∉ s.data.toList := by
  intro hm
  obtain ⟨x, y, hxy⟩ := List.append_of_mem hm
  have : Strings.contains s (GoString.ofList [b] hb) = true :=
    (Strings.contains_iff _ _).2 ⟨x, y, by simp [GoString.ofList, hxy]⟩
  simp_all

/-- `strconv.Itoa` writes digits and "-": no "(" and no ":". -/
theorem not_mem_itoa (b : UInt8) (hb : b = 40 ∨ b = 58) (i : Int64) : b ∉ (Strconv.itoa i).data.toList := by
  have h2 := (Strconv.natDigits_spec i.toInt.natAbs).2.1
  rw [Strconv.itoa_data]
  intro hm
  have hd : ∀ c ∈ Strconv.natDigits i.toInt.natAbs, c ≠ b := by
    intro c hc e
    subst e
    have := (h2 c hc).1
    rcases hb with rfl | rfl <;> simp [Strconv.digitVal] at this
  split at hm
  · simp only [List.mem_cons] at hm
    rcases hm with e | hm
    · rcases hb with rfl | rfl <;> simp at e
    · exact hd b hm rfl
  · exact hd b hm rfl


/-- The bytes of the text of `generateNodeName`. -/
theorem text_data (name c : GoString) (index : Int64) (T : GoString)
    (hf : [37, 115, 40, 37, 100, 58, 37, 118, 41].length < 2 ^ 63)
    (hT : T = sprintfText (GoString.ofList [37, 115, 40, 37, 100, 58, 37, 118, 41] hf)
      [FmtArg.str "string" name, FmtArg.int "int" index, FmtArg.str "string" c])
    (hn : name.size < 2 ^ 40) (hc : c.size < 2 ^ 40) :
    T.data.toList =
      name.data.toList ++ 40 :: ((Strconv.itoa index).data.toList ++ 58 :: (c.data.toList ++ [41])) := by
  subst hT
  have h1 := Fmt.length_valueText (a := .int "" index) rfl
  simp only [Fmt.maxLen, Fmt.intBytes_eq_itoa, Array.length_toList] at h1
  rw [sprintfText_data (l := name.data.toList ++ 40 :: (Fmt.intBytes index ++ 58 :: (c.data.toList ++ [41])))]
  · rw [Fmt.intBytes_eq_itoa]
  · simp [Fmt.fmtBytes, Fmt.verbText, Fmt.valueText, GoString.ofList]
  · simp only [GoString.size] at hn hc
    simp only [List.length_append, List.length_cons, Fmt.intBytes_eq_itoa, Array.length_toList, List.length_nil]
    omega

/-- A string with the bytes of `strconv.Itoa(i)` at the place of `pre` in `T` is
`strconv.Itoa(i)`. -/
theorem eq_itoa_of_slice (T r : GoString) (pre rest : List UInt8) (i : Int64)
    (hT : T.data.toList = pre ++ ((Strconv.itoa i).data.toList ++ rest))
    (hsz : r.data.size = (Strconv.itoa i).data.size)
    (h : ∀ k, k < r.data.size → r.data[k]! = T.data[pre.length + k]!) : r = Strconv.itoa i := by
  have hl : T.data.size = pre.length + ((Strconv.itoa i).data.size + rest.length) := by
    rw [← Array.length_toList, hT]
    simp
  apply GoString.ext'
  apply List.ext_getElem (by simp [hsz])
  intro k h1 h2
  simp only [Array.length_toList] at h1 h2
  have hk := h k h1
  rw [getElem!_pos r.data k h1, getElem!_pos T.data (pre.length + k) (by omega)] at hk
  simp only [Array.getElem_toList, hk]
  have e : T.data[pre.length + k] = T.data.toList[pre.length + k]'(by simp; omega) := by simp
  rw [e]
  simp only [hT]
  rw [List.getElem_append_right (by omega)]
  rw [List.getElem_append_left (by simp; omega)]
  simp

/-- The "(" that `fmt.Sprintf` wrote is the first one. -/
theorem index_open (T name : GoString) (index : Int64) (rest : List UInt8)
    (hT : T.data.toList = name.data.toList ++ 40 :: ((Strconv.itoa index).data.toList ++ 58 :: rest))
    (h40 : (40 : UInt8) ∉ name.data.toList) (hb : [(40 : UInt8)].length < 2 ^ 63) :
    (Strings.indexGo T (GoString.ofList [40] hb)).toInt = name.data.size := by
  rw [indexGo_single T 40 _ _ h40 hT hb, Array.length_toList]

/-- The ":" that `fmt.Sprintf` wrote is the first one. -/
theorem index_colon (T name : GoString) (index : Int64) (rest : List UInt8)
    (hT : T.data.toList = name.data.toList ++ 40 :: ((Strconv.itoa index).data.toList ++ 58 :: rest))
    (h58 : (58 : UInt8) ∉ name.data.toList) (hb : [(58 : UInt8)].length < 2 ^ 63) :
    (Strings.indexGo T (GoString.ofList [58] hb)).toInt = name.data.size + 1 + (Strconv.itoa index).data.size := by
  have hn : (58 : UInt8) ∉ name.data.toList ++ 40 :: (Strconv.itoa index).data.toList := by
    have := not_mem_itoa 58 (Or.inr rfl) index
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨h58, by decide, this⟩
  rw [indexGo_single T 58 _ rest hn (by rw [hT]; simp) hb]
  simp
  omega

/-- The bytes between the "(" and the ":" are `strconv.Itoa(index)`. -/
theorem eq_itoa_of_slice' (T r name : GoString) (i : Int64) (rest : List UInt8) (lo hi : Int64)
    (hT : T.data.toList = name.data.toList ++ 40 :: ((Strconv.itoa i).data.toList ++ 58 :: rest))
    (hs : (r.data.size : Int) = hi.toInt - (lo.toInt + 1) ∧
      ∀ k, k < r.data.size → r.data[k]! = T.data[(lo.toInt + 1).toNat + k]!)
    (hlo : lo.toInt = name.data.size) (hhi : hi.toInt = name.data.size + 1 + (Strconv.itoa i).data.size) :
    r = Strconv.itoa i := by
  apply eq_itoa_of_slice T r (name.data.toList ++ [40]) (58 :: rest) i (by rw [hT]; simp)
  · omega
  · intro k hk
    rw [hs.2 k hk]
    congr 2
    simp only [List.length_append, Array.length_toList, List.length_cons, List.length_nil]
    omega

/-- The bound of the length of `r.Replace(s)`. -/
theorem size_replacerText (x : Replacer) (s : GoString) :
    (Strings.replacerText (some x) s).data.size ≤ (s.size + 1) * (2 * Strings.maxNew x + 1) := by
  have := Strings.length_replacerBytes x s
  simp only [Strings.replacerText, GoString.ofBytes]
  split
  · simpa using this
  · simp

theorem GenerateNodeName.correct : GenerateNodeName.spec := by
  intro name index desc
  have hm : Strings.maxNew (Strings.replacerOf [GoString.ofList [40] (by decide), default,
      GoString.ofList [41] (by decide), default]) = 0 := by decide
  have hr := fun s => size_replacerText (Strings.replacerOf [GoString.ofList [40] (by decide), default,
      GoString.ofList [41] (by decide), default]) s
  simp only [hm, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hr
  vcgen [GenerateNodeName, RecoverIndexFromNodeName]
  all_goals go_norm
  all_goals try have hOpen := (‹_ = _ ∧ Strings.IsFirstIndex _ [40] _›).1
  all_goals try have hColon := (‹_ = _ ∧ Strings.IsFirstIndex _ [58] _›).1
  all_goals (try (simp; done))
  all_goals obtain ⟨⟨hn, hd⟩, hc40, hc58⟩ : ((name.data.size : Int) < 1000000000000 ∧
      (desc.data.size : Int) < 1000000000000) ∧
      Strings.contains name (GoString.ofList [40] (by decide)) = false ∧
      Strings.contains name (GoString.ofList [58] (by decide)) = false := by assumption
  all_goals have h40 := not_mem_of_contains name 40 (by decide) hc40
  all_goals have h58 := not_mem_of_contains name 58 (by decide) hc58
  all_goals (try omega)
  all_goals (try (refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_right (hr _) 0) 21) _) 9) ?_; omega))
  all_goals obtain ⟨hT, -⟩ := ‹_ = sprintfText _ _ ∧ _›
  all_goals have hTd := text_data name _ index _ _ hT (by simp only [GoString.size]; omega) (by refine Nat.lt_of_le_of_lt (hr _) ?_; omega)
  all_goals have hi40 := index_open _ _ _ _ hTd h40 (by decide)
  all_goals have hi58 := index_colon _ _ _ _ hTd h58 (by decide)
  all_goals have hlen := Fmt.length_valueText (a := .int "" index) rfl
  all_goals simp only [Fmt.maxLen, Fmt.intBytes_eq_itoa, Array.length_toList] at hlen
  all_goals (simp only [hi40, hi58, Array.length_toList, List.length_append, List.length_cons,
    List.length_nil] at *)
  all_goals go_norm
  all_goals (have hTs := congrArg List.length hTd; simp only [Array.length_toList, List.length_append, List.length_cons, List.length_nil] at hTs)
  all_goals (try omega)
  all_goals have hreq := eq_itoa_of_slice' _ _ _ _ _ _ _ hTd ‹(_ : Int) = _ - _ ∧ ∀ k : Nat, _› ‹_› ‹_›
  all_goals simp only [hreq, Strconv.atoi_itoa, Prod.mk.injEq] at *
  all_goals simp_all

end examples.progress
