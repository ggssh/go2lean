/-
Proofs of the contracts in Unicode.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import Go2Lean.Gen.Unicode

open Go2Lean Std.WP

namespace Go2Lean.Unicode

/-! ## The tables

The facts that the contracts of `is` and `isExcludingLatin` need: the
`LatinOffset` is not negative, and no stride is 0. The kernel checks each
table. -/

/-- A table that `is` and `isExcludingLatin` can read. -/
def RangeTable.Ok (t : RangeTable) : Prop :=
  0 ≤ t.LatinOffset.toInt ∧ (∀ k, k < t.R16.data.size → (t.R16.data[k]!).Stride.toNat ≠ 0) ∧
    (∀ k, k < t.R32.data.size → (t.R32.data[k]!).Stride.toNat ≠ 0)

instance (t : RangeTable) : Decidable t.Ok := by unfold RangeTable.Ok; infer_instance

theorem RangeTable.Ok.latin {t : RangeTable} (h : t.Ok) : 0 ≤ t.LatinOffset.toInt := h.1

theorem RangeTable.Ok.r16 {t : RangeTable} (h : t.Ok) (i : Int) (hi : 0 ≤ i ∧ i < (t.R16.data.size : Int)) :
    ¬ ((t.R16.data[i.toNat]!).Stride.toNat : Int) = 0 := by
  have := h.2.1 i.toNat (by omega); omega

theorem RangeTable.Ok.r32 {t : RangeTable} (h : t.Ok) (i : Int) (hi : 0 ≤ i ∧ i < (t.R32.data.size : Int)) :
    ¬ ((t.R32.data[i.toNat]!).Stride.toNat : Int) = 0 := by
  have := h.2.2 i.toNat (by omega); omega

theorem _L_ok : _L.Ok := by decide +kernel
theorem _M_ok : _M.Ok := by decide +kernel
theorem _N_ok : _N.Ok := by decide +kernel
theorem _Nd_ok : _Nd.Ok := by decide +kernel
theorem _P_ok : _P.Ok := by decide +kernel
theorem _S_ok : _S.Ok := by decide +kernel
theorem _Lu_ok : _Lu.Ok := by decide +kernel
theorem _Ll_ok : _Ll.Ok := by decide +kernel
theorem _White_Space_ok : _White_Space.Ok := by decide +kernel

theorem _Lt_ok : _Lt.Ok := by decide +kernel

theorem _Zs_ok : _Zs.Ok := by decide +kernel

/-- The goals that the contract of `is` or `isExcludingLatin` gives for a table. -/
macro "table_ok " t:term : tactic => `(tactic| first
  | with_reducible exact RangeTable.Ok.latin $t
  | with_reducible exact RangeTable.Ok.r16 $t _ ‹_›
  | with_reducible exact RangeTable.Ok.r32 $t _ ‹_›)

/-! The ASCII entries of `properties`. The kernel checks the 128 entries. -/

theorem props_upper : ∀ k, k < 128 → ((properties.data[k]! &&& 96 = 32) ↔ (65 ≤ k ∧ k ≤ 90)) := by
  decide +kernel
theorem props_lower : ∀ k, k < 128 → ((properties.data[k]! &&& 96 = 64) ↔ (97 ≤ k ∧ k ≤ 122)) := by
  decide +kernel
theorem props_print : ∀ k, k < 128 → ((¬ properties.data[k]! &&& 128 = 0) ↔ (32 ≤ k ∧ k ≤ 126)) := by
  decide +kernel
theorem props_letter : ∀ k, k < 128 →
    ((¬ properties.data[k]! &&& 96 = 0) ↔ ((65 ≤ k ∧ k ≤ 90) ∨ (97 ≤ k ∧ k ≤ 122))) := by
  decide +kernel
theorem props_number : ∀ k, k < 128 → ((¬ properties.data[k]! &&& 4 = 0) ↔ (48 ≤ k ∧ k ≤ 57)) := by
  decide +kernel

theorem props_graphic : ∀ k, k < 128 → ((¬ properties.data[k]! &&& 144 = 0) ↔ (32 ≤ k ∧ k ≤ 126)) := by
  decide +kernel

theorem props_control : ∀ k, k < 128 → ((¬ properties.data[k]! &&& 1 = 0) ↔ (k ≤ 31 ∨ k = 127)) := by
  decide +kernel

theorem props_punct : ∀ k, k < 128 → ((¬ properties.data[k]! &&& 2 = 0) ↔
    ((33 ≤ k ∧ k ≤ 35) ∨ (37 ≤ k ∧ k ≤ 42) ∨ (44 ≤ k ∧ k ≤ 47) ∨ k = 58 ∨ k = 59 ∨ k = 63 ∨ k = 64 ∨
      (91 ≤ k ∧ k ≤ 93) ∨ k = 95 ∨ k = 123 ∨ k = 125)) := by
  decide +kernel

theorem props_symbol : ∀ k, k < 128 → ((¬ properties.data[k]! &&& 8 = 0) ↔
    (k = 36 ∨ k = 43 ∨ (60 ≤ k ∧ k ≤ 62) ∨ k = 94 ∨ k = 96 ∨ k = 124 ∨ k = 126)) := by
  decide +kernel

/-- The ASCII part of a contract: the entry of `properties` for `r`. -/
theorem props_index (r : Int32) (h : 0 ≤ r.toInt ∧ r.toInt ≤ 127) :
    ((((r.toInt % 256).toNat : Nat) : Int)).toNat = r.toInt.toNat := by omega

set_option hygiene false in
macro "ascii_prop " l:ident : tactic => `(tactic| (
  go_norm
  rename_i b hr _ hb
  rw [hb, props_index r hr, $l:ident _ (by omega)]
  omega))

/-- Each entry of `CaseRanges` has 3 deltas. The kernel checks the table. -/
theorem caseRanges_delta : ∀ k, k < _CaseRanges.data.size → (_CaseRanges.data[k]!).Delta.data.size = 3 := by
  decide +kernel

theorem is16.correct : is16.spec := by
  intro ranges r
  vcgen [is16]
  all_goals (try (go_norm <;> go_divmod <;> go_square <;> go_nowrap <;> go_divmod <;> go_square <;> omega))
  all_goals go_norm
  all_goals go_inst_ne
go_spec is16.correct

theorem is32.correct : is32.spec := by
  intro ranges r
  vcgen [is32]
  all_goals (try (go_norm <;> go_divmod <;> go_square <;> go_nowrap <;> go_divmod <;> go_square <;> omega))
  all_goals go_norm
  all_goals go_inst_ne
go_spec is32.correct

theorem is.correct : is.spec := by
  intro t r
  vcgen [is]
  all_goals go_auto
  all_goals (go_norm; grind)
go_spec is.correct

theorem isExcludingLatin.correct : isExcludingLatin.spec := by
  intro t r
  vcgen [isExcludingLatin]
  -- The entries of r16[off:] are entries of r16, so no stride is 0.
  case vc6 =>
    go_norm
    rename_i hpre _ i hi _ hsl _
    intro hz
    obtain ⟨h0, h16, -⟩ := hpre
    obtain ⟨hsz, hk⟩ := hsl
    rw [hk _ (by omega)] at hz
    have h := h16 (t.LatinOffset.toInt + i) ⟨by omega, by omega⟩
    rw [show (t.LatinOffset.toInt + i).toNat = t.LatinOffset.toInt.toNat + i.toNat by omega] at h
    exact h hz
  all_goals go_auto
  all_goals go_norm; grind
go_spec isExcludingLatin.correct

theorem IsUpper.correct : IsUpper.spec := by
  intro r
  vcgen [IsUpper]
  case vc3 => ascii_prop props_upper
  case vc4 | vc5 | vc6 => table_ok _Lu_ok
  all_goals go_auto
go_spec IsUpper.correct

theorem IsLower.correct : IsLower.spec := by
  intro r
  vcgen [IsLower]
  case vc3 => ascii_prop props_lower
  case vc4 | vc5 | vc6 => table_ok _Ll_ok
  all_goals go_auto
go_spec IsLower.correct

theorem lookupCaseRange.correct : lookupCaseRange.spec := by
  intro r cr
  vcgen [lookupCaseRange]
  all_goals go_auto
go_spec lookupCaseRange.correct

theorem convertCase.correct : convertCase.spec := by
  intro c r cr
  vcgen [convertCase]
  all_goals go_auto
go_spec convertCase.correct

theorem to.correct : to.spec := by
  intro c r cr
  vcgen [to]
  all_goals go_auto
go_spec to.correct

theorem To.correct : To.spec := by
  intro c r
  vcgen [To]
  rename_i i hi
  have h2 : i.toNat < _CaseRanges.data.size := (Int.toNat_lt hi.1).2 hi.2
  have := caseRanges_delta i.toNat h2
  simp only [this]; rfl
go_spec To.correct

theorem ToUpper.correct : ToUpper.spec := by
  intro r
  vcgen [ToUpper]
  all_goals go_auto
go_spec ToUpper.correct

theorem ToLower.correct : ToLower.spec := by
  intro r
  vcgen [ToLower]
  all_goals go_auto
go_spec ToLower.correct

theorem IsPrint.correct : IsPrint.spec := by
  intro r
  vcgen [IsPrint]
  case vc3 => ascii_prop props_print
  all_goals (try table_ok _L_ok)
  all_goals (try table_ok _M_ok)
  all_goals (try table_ok _N_ok)
  all_goals (try table_ok _P_ok)
  all_goals (try table_ok _S_ok)
  all_goals go_auto
go_spec IsPrint.correct

theorem IsLetter.correct : IsLetter.spec := by
  intro r
  vcgen [IsLetter]
  case vc3 => ascii_prop props_letter
  case vc4 | vc5 | vc6 => table_ok _L_ok
  all_goals go_auto
go_spec IsLetter.correct

theorem IsNumber.correct : IsNumber.spec := by
  intro r
  vcgen [IsNumber]
  case vc3 => ascii_prop props_number
  case vc4 | vc5 | vc6 => table_ok _N_ok
  all_goals go_auto
go_spec IsNumber.correct

theorem IsSpace.correct : IsSpace.spec := by
  intro r
  vcgen [IsSpace]
  all_goals (try table_ok _White_Space_ok)
  all_goals go_auto
go_spec IsSpace.correct

theorem IsDigit.correct : IsDigit.spec := by
  intro r
  vcgen [IsDigit]
  all_goals (try table_ok _Nd_ok)
  all_goals go_auto
go_spec IsDigit.correct

theorem IsGraphic.correct : IsGraphic.spec := by
  intro r
  vcgen [IsGraphic]
  all_goals (try ascii_prop props_graphic)
  all_goals (try table_ok _L_ok)
  all_goals (try table_ok _M_ok)
  all_goals (try table_ok _N_ok)
  all_goals (try table_ok _P_ok)
  all_goals (try table_ok _S_ok)
  all_goals (try table_ok _Zs_ok)
  all_goals go_auto
go_spec IsGraphic.correct

theorem IsControl.correct : IsControl.spec := by
  intro r
  vcgen [IsControl]
  all_goals (try ascii_prop props_control)
  all_goals go_auto
go_spec IsControl.correct

theorem IsMark.correct : IsMark.spec := by
  intro r
  vcgen [IsMark]
  all_goals (try table_ok _M_ok)
  all_goals go_auto
go_spec IsMark.correct

theorem IsPunct.correct : IsPunct.spec := by
  intro r
  vcgen [IsPunct]
  all_goals (try ascii_prop props_punct)
  all_goals (try table_ok _P_ok)
  all_goals go_auto
go_spec IsPunct.correct

theorem IsSymbol.correct : IsSymbol.spec := by
  intro r
  vcgen [IsSymbol]
  all_goals (try ascii_prop props_symbol)
  all_goals (try table_ok _S_ok)
  all_goals go_auto
go_spec IsSymbol.correct

theorem IsTitle.correct : IsTitle.spec := by
  intro r
  vcgen [IsTitle]
  all_goals (try table_ok _Lt_ok)
  all_goals go_auto
go_spec IsTitle.correct

theorem ToTitle.correct : ToTitle.spec := by
  intro r
  vcgen [ToTitle]
  all_goals go_auto
go_spec ToTitle.correct

end Go2Lean.Unicode
