/-
Proofs of the contracts in Textmore.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.textmore.textmore_gen

open Go2Lean Std.WP

namespace examples.textmore

theorem SplitN.correct : SplitN.spec := by
  intro s sep n
  go_verify [SplitN]
go_spec SplitN.correct

theorem Replace.correct : Replace.spec := by
  intro s old new n
  go_verify [Replace]
go_spec Replace.correct

theorem ReplaceAll.correct : ReplaceAll.spec := by
  intro s old new
  go_verify [ReplaceAll]
go_spec ReplaceAll.correct

theorem Count.correct : Count.spec := by
  intro s sub
  go_verify [Count]
go_spec Count.correct

theorem LastIndex.correct : LastIndex.spec := by
  intro s sub
  go_verify [LastIndex]
go_spec LastIndex.correct

theorem IndexByte.correct : IndexByte.spec := by
  intro s c
  go_verify [IndexByte]
go_spec IndexByte.correct

theorem Repeat.correct : Repeat.spec := by
  intro s n
  go_verify [Repeat]
go_spec Repeat.correct

theorem RepeatSigned.correct : RepeatSigned.spec := by
  intro s n
  have := Int8.toInt_lt n
  go_verify [RepeatSigned]
go_spec RepeatSigned.correct

theorem Fields.correct : Fields.spec := by
  intro s
  go_verify [Fields]
go_spec Fields.correct

theorem ToUpper.correct : ToUpper.spec := by
  intro s
  vcgen [ToUpper]
  all_goals first
    | (simp only [Go2Lean.natCast_eq_cast] at *; omega)
    | (rename_i r h; exact h.1)
    | (rename_i r h hs; subst hs; rw [h.1]; decide)
go_spec ToUpper.correct

theorem EqualFold.correct : EqualFold.spec := by
  intro s t
  go_verify [EqualFold]
go_spec EqualFold.correct

theorem Trim.correct : Trim.spec := by
  intro s cutset
  go_verify [Trim]
go_spec Trim.correct

theorem TrimLeft.correct : TrimLeft.spec := by
  intro s cutset
  go_verify [TrimLeft]
go_spec TrimLeft.correct

theorem TrimRight.correct : TrimRight.spec := by
  intro s cutset
  go_verify [TrimRight]
go_spec TrimRight.correct

theorem TrimSlashes.correct : TrimSlashes.spec := by
  intro s
  vcgen [TrimSlashes]
  all_goals rename_i r h
  · simp [h.2.2.2.2 (by decide) (by decide)]
  · have := h.2.2.1
    simp only [Go2Lean.natCast_eq_cast] at *
    omega
go_spec TrimSlashes.correct

theorem FormatInt.correct : FormatInt.spec := by
  intro i base
  go_verify [FormatInt]
go_spec FormatInt.correct

theorem FormatIntAnyBase.correct : FormatIntAnyBase.spec := by
  intro i base
  vcgen [FormatIntAnyBase, Std.strconvFormatInt]
go_spec FormatIntAnyBase.correct

theorem FormatUint.correct : FormatUint.spec := by
  intro u
  go_verify [FormatUint]
go_spec FormatUint.correct

theorem HexRoundTrip.correct : HexRoundTrip.spec := by
  intro i
  go_verify [HexRoundTrip]
go_spec HexRoundTrip.correct

theorem BinRoundTrip.correct : BinRoundTrip.spec := by
  intro u
  go_verify [BinRoundTrip]
go_spec BinRoundTrip.correct

theorem ParseBool.correct : ParseBool.spec := by
  intro s
  vcgen [ParseBool]
  rename_i v e h
  obtain ⟨-, h2, h3⟩ := h
  simp only at h2 h3
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩ <;> subst hs <;>
    simp [Strconv.trueStrs, Strconv.falseStrs] at h2 h3 <;> simp_all
go_spec ParseBool.correct

theorem FormatBool.correct : FormatBool.spec := by
  intro b
  go_verify [FormatBool]
go_spec FormatBool.correct

theorem BoolRoundTrip.correct : BoolRoundTrip.spec := by
  intro b
  go_verify [BoolRoundTrip]
go_spec BoolRoundTrip.correct

theorem Quote.correct : Quote.spec := by
  intro s
  go_verify [Quote]
go_spec Quote.correct

theorem ParseUintAny.correct : ParseUintAny.spec := by
  intro s
  vcgen [ParseUintAny]
  rename_i v e h
  intro ⟨hp, hc⟩
  have h0 : s.data.toList.head? ≠ some 48 := by
    intro h0
    apply hp
    rw [Strings.hasPrefix_iff]
    cases hs : s.data.toList with
    | nil => simp [hs] at h0
    | cons c t =>
      simp only [hs, List.head?_cons, Option.some.injEq] at h0
      exact ⟨t, by simp [h0]⟩
  have hu : 95 ∉ s.data.toList := by
    intro hm
    apply hc
    rw [Strings.contains_iff]
    obtain ⟨a, b, hab⟩ := List.append_of_mem hm
    exact ⟨a, b, by simp [hab]⟩
  have := Strconv.parseUint_base0_eq s 32 h0 hu
  have hd := (Strconv.parseUint_decimal s 32 (by decide)).1
  rw [← this, ← h] at hd
  simp only at hd
  rw [hd]
  have h32 : ((2 ^ (32 : Int64).toInt.toNat : Nat) : Int) = 4294967296 := by decide
  rw [h32]
  omega
go_spec ParseUintAny.correct

theorem ParseIntAny.correct : ParseIntAny.spec := by
  intro s
  vcgen [ParseIntAny]
  rename_i v e h
  have := Strconv.parseIntWith_range "ParseInt" s 0 16 32768 (by decide) (by decide)
  simp only [Strconv.parseInt] at h
  rw [← h] at this
  simp only at this
  omega
go_spec ParseIntAny.correct

theorem ParseIntBase.correct : ParseIntBase.spec := by
  intro s base
  vcgen [ParseIntBase]
  rename_i v e h
  intro hb
  have := Strconv.parseInt_base_err s base 64 (by omega)
  rw [← h] at this
  exact this
go_spec ParseIntBase.correct

theorem Runes.correct : Runes.spec := by
  intro s
  go_verify [Runes]
go_spec Runes.correct

theorem FromRunes.correct : FromRunes.spec := by
  intro rs
  go_verify [FromRunes]
go_spec FromRunes.correct

theorem FromRune.correct : FromRune.spec := by
  intro r
  go_verify [FromRune]
go_spec FromRune.correct

theorem RunesRoundTrip.correct : RunesRoundTrip.spec := by
  intro s
  go_verify [RunesRoundTrip]
go_spec RunesRoundTrip.correct

theorem Slug.correct : Slug.spec := by
  intro s
  go_verify [Slug]
go_spec Slug.correct

theorem ToValidUTF8.correct : ToValidUTF8.spec := by
  intro s repl
  go_verify [ToValidUTF8]
go_spec ToValidUTF8.correct

theorem IndexRune.correct : IndexRune.spec := by
  intro s r
  go_verify [IndexRune]
go_spec IndexRune.correct

theorem IndexAny.correct : IndexAny.spec := by
  intro s chars r
  go_verify [IndexAny]
go_spec IndexAny.correct

theorem LastIndexAny.correct : LastIndexAny.spec := by
  intro s chars c
  go_verify [LastIndexAny]
go_spec LastIndexAny.correct

theorem Compare.correct : Compare.spec := by
  intro a b
  go_verify [Compare]
go_spec Compare.correct

theorem CutAffixes.correct : CutAffixes.spec := by
  intro s «prefix» suffix
  go_verify [CutAffixes]
go_spec CutAffixes.correct

theorem SplitAfterParts.correct : SplitAfterParts.spec := by
  intro s sep n
  go_verify [SplitAfterParts]
go_spec SplitAfterParts.correct

theorem AppendNumbers.correct : AppendNumbers.spec := by
  intro i u base b
  go_verify [AppendNumbers]
go_spec AppendNumbers.correct

theorem Unquoted.correct : Unquoted.spec := by
  intro s
  vcgen [Unquoted]
  all_goals (try go_auto)
  -- The spec of strconv.Unquote for a double-quoted ASCII literal: the
  -- literal is 34, the bytes of s, and 34.
  case vc3 =>
    go_norm
    rename_i pre a5 a4 a3 b hspec hne h5 h4 _ _ _
    have hlit : a4.data.toList = 34 :: (s.data.toList ++ [34]) := by
      rw [h4.1, h5.1]; simp [GoString.ofList]
    have hq := GoString.forall_mem_of_index (P := fun x => ((¬ (x.toNat : Int) = 34 ∧ ¬ (x.toNat : Int) = 92) ∧ ¬ (x.toNat : Int) = 10) ∧ (x.toNat : Int) < 128) pre.1
    exact absurd (hspec.2.2.2 s.data.toList hlit (fun hm => by have := hq _ hm; simp at this)
      (fun hm => by have := hq _ hm; simp at this) (fun hm => by have := hq _ hm; simp at this)
      (fun x hx => by have := hq x hx; omega)).1 hne
  case vc4 =>
    go_norm
    rename_i pre a5 a4 a3 h5 h4 hspec _ _ _
    have hlit : a4.data.toList = 34 :: (s.data.toList ++ [34]) := by
      rw [h4.1, h5.1]; simp [GoString.ofList]
    have hq := GoString.forall_mem_of_index (P := fun x => ((¬ (x.toNat : Int) = 34 ∧ ¬ (x.toNat : Int) = 92) ∧ ¬ (x.toNat : Int) = 10) ∧ (x.toNat : Int) < 128) pre.1
    exact GoString.eq_of_toList (hspec.2 s.data.toList hlit (fun hm => by have := hq _ hm; simp at this)
      (fun hm => by have := hq _ hm; simp at this) (fun hm => by have := hq _ hm; simp at this)
      (fun x hx => by have := hq x hx; omega))
go_spec Unquoted.correct

theorem Raw.correct : Raw.spec := by
  intro s
  vcgen [Raw]
  all_goals (try go_auto)
  -- The spec of strconv.Unquote for a backquoted literal.
  case vc3 =>
    go_norm
    rename_i pre a5 a4 a3 b hspec hne h5 h4 _ _ _
    have hlit : a4.data.toList = 96 :: (s.data.toList ++ [96]) := by
      rw [h4.1, h5.1]; simp [GoString.ofList]
    have hq := GoString.forall_mem_of_index (P := fun x => ¬ (x.toNat : Int) = 96 ∧ ¬ (x.toNat : Int) = 13) pre.1
    exact absurd (hspec.2.2.1 s.data.toList hlit (fun hm => by have := hq _ hm; simp at this)
      (fun hm => by have := hq _ hm; simp at this)).1 hne
  case vc4 =>
    go_norm
    rename_i pre a5 a4 a3 h5 h4 hspec _ _ _
    have hlit : a4.data.toList = 96 :: (s.data.toList ++ [96]) := by
      rw [h4.1, h5.1]; simp [GoString.ofList]
    have hq := GoString.forall_mem_of_index (P := fun x => ¬ (x.toNat : Int) = 96 ∧ ¬ (x.toNat : Int) = 13) pre.1
    exact GoString.eq_of_toList (hspec.1 s.data.toList hlit (fun hm => by have := hq _ hm; simp at this)
      (fun hm => by have := hq _ hm; simp at this))
go_spec Raw.correct

theorem UnquoteAny.correct : UnquoteAny.spec := by
  intro s
  go_verify [UnquoteAny]
go_spec UnquoteAny.correct

theorem NextChar.correct : NextChar.spec := by
  intro s q
  vcgen [NextChar]
  all_goals (try go_auto)
  case vc1 =>
    go_norm
    rename_i r mb tail err h _ _
    rcases h with ⟨hb, hs⟩ | he
    · exact ⟨fun _ => by omega, fun h => absurd hb h⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp [GoString.ofBytes, errorsSentinel]
go_spec NextChar.correct

theorem Backquotable.correct : Backquotable.spec := by
  intro s
  go_verify [Backquotable]
go_spec Backquotable.correct

theorem QuoteChar.correct : QuoteChar.spec := by
  intro r
  go_verify [QuoteChar]
go_spec QuoteChar.correct

theorem QuoteAll.correct : QuoteAll.spec := by
  intro s r
  go_verify [QuoteAll]
go_spec QuoteAll.correct

theorem AppendQuoted.correct : AppendQuoted.spec := by
  intro s r
  go_verify [AppendQuoted]
go_spec AppendQuoted.correct

theorem Prefix.correct : Prefix.spec := by
  intro s
  go_verify [Prefix]
go_spec Prefix.correct

theorem Printable.correct : Printable.spec := by
  intro r
  go_verify [Printable]
go_spec Printable.correct

theorem QuoteASCII.correct : QuoteASCII.spec := by
  intro s
  vcgen [QuoteASCII]
  all_goals go_norm
  -- The spec of strconv.Quote for printable ASCII: the bytes of s in quotes.
  all_goals
    obtain ⟨pre, -⟩ : (∀ i : Int, 0 ≤ i ∧ i < s.data.size → _) ∧ _ := by assumption
    have hasc : ∀ j (hj : j < s.data.size),
        32 ≤ s.data[j].toNat ∧ s.data[j].toNat < 127 ∧ s.data[j] ≠ 34 ∧ s.data[j] ≠ 92 := by
      intro j hj
      have := pre j ⟨by omega, by omega⟩
      simp only [Int.toNat_natCast, getElem!_pos s.data j hj] at this
      refine ⟨by omega, by omega, fun e => by simp [e] at this, fun e => by simp [e] at this⟩
  case vc1 | vc2 | vc3 =>
    rename_i _ r hspec _
    obtain ⟨h1, h2, h3, -⟩ := Go2Lean.Std.quoted_bytes s r 34 (hspec.2.2 (by omega) hasc)
    first
      | omega
      | (simp [h2]; done)
      | (simp [h3]; done)
      | (have e : (↑s.data.size + 1 : Int).toNat = s.data.size + 1 := by omega
         rw [e, h3]; rfl)
  case vc4 =>
    rename_i _ r hspec i hi _
    obtain ⟨-, -, -, h4⟩ := Go2Lean.Std.quoted_bytes s r 34 (hspec.2.2 (by omega) hasc)
    have e : (i + 1).toNat = i.toNat + 1 := by omega
    rw [e, h4 i.toNat (by omega)]
go_spec QuoteASCII.correct

end examples.textmore
