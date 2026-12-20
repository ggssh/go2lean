/-
Proofs of the contracts in Text.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.text.text_gen

open Go2Lean Std.WP

namespace examples.text

theorem Join3.correct : Join3.spec := by
  intro a sep b
  go_verify [Join3]
go_spec Join3.correct

theorem Split.correct : Split.spec := by
  intro s sep
  go_verify [Split]
go_spec Split.correct

theorem Port.correct : Port.spec := by
  intro s
  vcgen [Port]
  rename_i v e h
  have hd := Strconv.parseUint_decimal s 16 (by decide)
  have h16 : (16 : Int64).toInt.toNat = 16 := by decide
  rw [← h, h16] at hd
  simp only [Nat.reducePow] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  refine ⟨by rw [h1]; omega, fun he => ?_⟩
  rw [conv_uint64_uint16, Nat.mod_eq_of_lt h3]
  exact h2 he
go_spec Port.correct

theorem Hex64.correct : Hex64.spec := by
  intro s
  go_verify [Hex64]
go_spec Hex64.correct

theorem Bin.correct : Bin.spec := by
  intro s
  go_verify [Bin]
go_spec Bin.correct

theorem Base36.correct : Base36.spec := by
  intro s
  go_verify [Base36]
go_spec Base36.correct

theorem BadBitSize.correct : BadBitSize.spec := by
  intro s
  vcgen [BadBitSize]
  rename_i v e h
  have := Strconv.parseUint_bitSize_err s 10 65 (by decide)
  rw [← h] at this
  exact this
go_spec BadBitSize.correct

theorem Errorf.correct : Errorf.spec := by
  intro s n
  go_verify [Errorf]
go_spec Errorf.correct

theorem HasPrefix.correct : HasPrefix.spec := by
  intro s «prefix»
  vcgen [HasPrefix]
  rename_i r h
  rw [r.1] at h
  have := Strings.hasPrefix_size s «prefix» h
  simp only [GoString.size, Go2Lean.natCast_eq_cast] at *
  omega
go_spec HasPrefix.correct

theorem Index.correct : Index.spec := by
  intro s sub
  vcgen [Index]
  case vc1 r h => exact h.2.lower
  case vc2 r h hr => simpa [GoString.size] using (h.2.found hr).1
go_spec Index.correct

theorem Cut.correct : Cut.spec := by
  intro s sep
  vcgen [Cut]
  rename_i b a f h
  have := Strings.cut_spec s sep
  rw [← h] at this
  simp only at this
  simp only [GoString.size, GoString.eq_default_iff, Go2Lean.natCast_eq_cast] at *
  refine ⟨fun hf => by have := this.1 hf; omega, fun hf => ?_⟩
  have ⟨h1, h2⟩ := this.2 (by simpa using hf)
  exact ⟨h1, by rw [h2]⟩
go_spec Cut.correct

theorem Contains.correct : Contains.spec := by
  intro s sub
  vcgen [Contains]
  case vc1 r h => rw [h.1]; exact Strings.contains_iff_indexGo s sub
  case vc2 r h hr =>
    rw [h.1] at hr
    have := Strings.contains_size s sub hr
    simp only [GoString.size, Go2Lean.natCast_eq_cast] at *
    omega
go_spec Contains.correct

theorem HasSuffix.correct : HasSuffix.spec := by
  intro s suffix
  vcgen [HasSuffix]
  rename_i r h hr
  rw [h.1] at hr
  have := Strings.hasSuffix_size s suffix hr
  simp only [GoString.size, Go2Lean.natCast_eq_cast] at *
  omega
go_spec HasSuffix.correct

theorem TrimPrefix.correct : TrimPrefix.spec := by
  intro s «prefix»
  vcgen [TrimPrefix]
  case vc1 r h hp =>
    have hl := congrArg List.length (h.2.1 hp)
    simp only [List.length_append, Array.length_toList] at hl
    simp only [Go2Lean.natCast_eq_cast]
    omega
  case vc2 r h hp =>
    exact h.2.2 (by simpa using hp)
go_spec TrimPrefix.correct

theorem TrimSuffix.correct : TrimSuffix.spec := by
  intro s suffix
  vcgen [TrimSuffix]
  case vc1 r h hp =>
    have hl := congrArg List.length (h.2.1 hp)
    simp only [List.length_append, Array.length_toList] at hl
    simp only [Go2Lean.natCast_eq_cast]
    omega
  case vc2 r h hp =>
    exact h.2.2 (by simpa using hp)
go_spec TrimSuffix.correct

theorem TrimSpace.correct : TrimSpace.spec := by
  intro s
  vcgen [TrimSpace]
  all_goals subst_vars
  · go_auto
  · simp [(Strings.trimSpace_space s).1]
  · simp [(Strings.trimSpace_space s).2]
go_spec TrimSpace.correct

/-- The default proof combines the length bounds even if either trim
does not match (#365). -/
theorem trim_size_le (s pre suf : GoString) :
    ⦃ True ⦄ (do
      let t ← Std.stringsTrimPrefix s pre
      Std.stringsTrimSuffix t suf)
    ⦃ fun r => (r.size : Int) ≤ s.size ⦄ := by
  go_verify []

/-- An ASCII lowercasing and a replacement by a shorter string can
precede a trim without increasing the original byte count. -/
theorem normalize_size_le (s old new : GoString) (n : Int)
    (ha : Strings.isAscii s.data.toList = true) (ho : old.size ≠ 0) (hn : new.size ≤ old.size) :
    (Strings.trimSpace (Strings.replace (Strings.toLower s) old new n)).size ≤ s.size := by
  go_auto

theorem Join2.correct : Join2.spec := by
  intro a b sep
  vcgen [Join2]
  case vc1 h =>
    simp [Slice.ofList, Strings.sizes, GoString.size, Go2Lean.natCast_eq_cast] at *
    omega
  case vc2 h r hr =>
    have := hr.2.2
    simp [Slice.ofList, Strings.sizes, GoString.size, Go2Lean.natCast_eq_cast] at *
    omega
go_spec Join2.correct

theorem ToLower.correct : ToLower.spec := by
  intro s
  vcgen [ToLower]
  all_goals try (go_norm; omega)
  all_goals subst_vars
  · exact Strings.toLower_empty
  · decide
go_spec ToLower.correct

theorem ParseInt8.correct : ParseInt8.spec := by
  intro s
  vcgen [ParseInt8]
  rename_i r e h
  have hd := Strconv.parseIntWith_decimal "ParseInt" s 8 128 (by decide) (by decide)
  simp only [Strconv.parseInt] at h
  rw [← h] at hd
  simp only at hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  apply Strconv.sign_split s
  all_goals intro hm hp hd
  all_goals simp only [Strconv.minus_eq, Strconv.plus_eq] at *
  all_goals simp only [hm, hp] at h1 h2 h3 ⊢
  all_goals simp only [true_and, Bool.false_eq_true, false_and, or_false, false_or, true_implies,
    and_true, not_true_eq_false, not_false_eq_true, and_false, false_implies] at h1 h2 h3 ⊢
  all_goals exact ⟨by rw [h1]; constructor <;> intro hh <;> omega,
    fun he => by first | exact h2 he | exact h3 he, by omega, by omega⟩
go_spec ParseInt8.correct

theorem ParseInt1.correct : ParseInt1.spec := by
  intro s
  go_verify [ParseInt1]
go_spec ParseInt1.correct

theorem ParseHex.correct : ParseHex.spec := by
  intro s
  go_verify [ParseHex]
go_spec ParseHex.correct

theorem Atoi.correct : Atoi.spec := by
  intro s
  vcgen [Atoi]
  rename_i r e h
  have hd := Strconv.parseIntWith_decimal "Atoi" s 0 (2 ^ 63) (by decide) (by decide)
  simp only [Strconv.atoi] at h
  rw [← h] at hd
  simp only at hd
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  simp only [Strconv.minus_eq, Strconv.plus_eq] at *
  apply Strconv.sign_split s
  all_goals intro hm hp hd
  all_goals simp only [hm, hp, hd] at h1 h2 h3 ⊢
  all_goals simp only [true_and, Bool.false_eq_true, false_and, or_false, false_or, true_implies,
    and_true, not_true_eq_false, not_false_eq_true, and_false, false_implies, Nat.reducePow] at h1 h2 h3 ⊢
  all_goals first
    | omega
    | exact ⟨fun hh => ⟨h1.2 (by omega), by have := h3 (h1.2 (by omega)); omega⟩, h3⟩
    | exact ⟨fun hh => by omega, h2⟩
    | exact ⟨fun hh => by omega, h3⟩
go_spec Atoi.correct

theorem Itoa.correct : Itoa.spec := by
  intro n
  vcgen [Itoa]
  all_goals subst_vars
  all_goals rename_i h
  all_goals try simp only [Strconv.minus_eq]
  · exact (Strconv.itoa_spec n).1 h
  · exact ((Strconv.itoa_spec n).2 h).1
  · exact ((Strconv.itoa_spec n).2 h).2
go_spec Itoa.correct

theorem RoundTrip.correct : RoundTrip.spec := by
  intro n
  vcgen [RoundTrip]
  rename_i t ht r e h
  subst ht
  rw [Strconv.atoi_itoa] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  exact ⟨rfl, rfl⟩
go_spec RoundTrip.correct

theorem Sprintf.correct : Sprintf.spec := by
  intro s n b
  go_verify [Sprintf]
go_spec Sprintf.correct

theorem Sprint.correct : Sprint.spec := by
  intro n s u
  go_verify [Sprint]
go_spec Sprint.correct

theorem Wrap.correct : Wrap.spec := by
  intro s
  vcgen [Wrap]
  all_goals rename_i r e h hs
  all_goals
    have hd := Strconv.parseIntWith_decimal "Atoi" s 0 (2 ^ 63) (by decide) (by decide)
    simp only [Strconv.atoi] at h
    rw [← h] at hd
    simp only at hd hs
    obtain ⟨h1, -, -, -, -⟩ := hd
    simp only [Strconv.minus_eq, Strconv.plus_eq, Nat.reducePow] at *
  · simp only [errorfW_ne_none, false_iff]
    have he : ¬ e = none := by simpa [Option.isSome_iff_ne_none] using hs
    rw [h1] at he
    intro hh
    apply he
    rcases hh with (hh | hh) | hh
    · left; omega
    · right; right; exact ⟨hh.1.1, hh.1.2, by omega⟩
    · right; left; exact ⟨hh.1.1, hh.1.2, by omega⟩
  · simp only [true_iff]
    have he : e = none := by simpa [Option.isSome_iff_ne_none] using hs
    rcases h1.1 he with hh | hh | hh
    · left; left; omega
    · right; exact ⟨⟨hh.1, hh.2.1⟩, by omega⟩
    · left; right; exact ⟨⟨hh.1, hh.2.1⟩, by omega⟩
go_spec Wrap.correct

theorem Format.correct : Format.spec := by
  intro a b c d e f g h t s
  go_verify [Format]
go_spec Format.correct

theorem FormatOther.correct : FormatOther.spec := by
  intro n s
  go_verify [FormatOther]
go_spec FormatOther.correct

theorem SprintAll.correct : SprintAll.spec := by
  intro a e t s
  go_verify [SprintAll]
go_spec SprintAll.correct

end examples.text
