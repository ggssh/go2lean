/-
Proofs of the contracts of package funcfields.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.funcfields.funcfields_gen

open Go2Lean Std.WP

namespace examples.funcfields

theorem Twice.correct : Twice.spec := by
  intro o x
  have h_o_Apply := fun a0 => GoM.triple_returns (GoFunc.call1 o.Apply a0)
  go_verify [Twice]
go_spec Twice.correct

theorem Then.correct : Then.spec := by
  intro a b x
  have h_a_Apply := fun a0 => GoM.triple_returns (GoFunc.call1 a.Apply a0)
  have h_b_Apply := fun a0 => GoM.triple_returns (GoFunc.call1 b.Apply a0)
  go_verify [Then]
go_spec Then.correct

-- The function of the result adds k: by hand, for the conversion of y.
theorem Adder.correct : Adder.spec := by
  intro k
  vcgen [Adder]
  all_goals (try go_fn_inst)
  case vc1 => simp
  case vc2 =>
    rename_i hk y hy
    have hy' : (Int64.ofInt y).toInt = y := Int64.toInt_ofInt_of_le (by omega) (by omega)
    go_norm
    rw [hy']
go_spec Adder.correct

-- The field of the literal that Adder gives is the function literal.
theorem AddTwice.correct : AddTwice.spec := by
  intro k x
  simp only [AddTwice, Adder, pure_bind]
  go_verify []
go_spec AddTwice.correct

theorem Range.Clamp.correct : Range.Clamp.spec := by
  intro r x
  go_verify [Range.Clamp]
go_spec Range.Clamp.correct

-- The field of the literal is the method value.
theorem ClampOp.correct : ClampOp.spec := by
  intro r x
  simp only [ClampOp]
  go_verify []
go_spec ClampOp.correct

theorem WithStep.correct : WithStep.spec := by
  intro m f
  have h_m_Step := fun a0 => GoM.triple_returns (GoFunc.call1 m.Step a0)
  have h_f := fun a0 => GoM.triple_returns (GoFunc.call1 f a0)
  go_verify [WithStep]
go_spec WithStep.correct

theorem Run.correct : Run.spec := by
  intro m n
  have h_m_Step := fun a0 => GoM.triple_returns (GoFunc.call1 m.Step a0)
  vcgen [Run]
  all_goals (try go_nodeep go_fn_inst)
  -- The loop step: the new state is the step of the old one.
  case vc6 =>
    go_norm
    have hcall := ‹GoFunc.call1 m.Step s = pure _›
    have hinv := ‹(_ : Nat) = _ ∧ _›
    have hlt := ‹i.toInt < n.toInt›
    obtain ⟨hmb, ⟨⟨hi0, hi1⟩, hi2⟩, e0, e1, e2⟩ := hinv
    have hv := GoM.valueD_eq_of (d := (0 : Int64)) hcall
    clear hcall
    refine ⟨by omega, ⟨⟨by omega, by omega⟩, by omega⟩, fun h => by omega, fun h => ?_, fun h => ?_⟩
    · have hs : s = m.State := Int64.toInt_inj.1 (e0 (by omega))
      rw [← hv, hs]
    · have hs : s = (GoFunc.call1 m.Step m.State).valueD 0 := Int64.toInt_inj.1 (e1 (by omega))
      rw [← hv, hs]
  go_vcs
go_spec Run.correct


theorem Copied.correct : Copied.spec := by
  intro k x
  simp only [Copied, Adder, pure_bind]
  go_verify []
go_spec Copied.correct

theorem CountTo.correct : CountTo.spec := by
  intro k n
  vcgen [CountTo]
  all_goals (try go_nodeep go_fn_inst)
  -- n = 1: the machine adds k once to 0.
  case vc4 =>
    obtain ⟨hst, hy⟩ := ‹_ ∧ ∀ y : Int, _›
    obtain ⟨_, hr1, _⟩ := ‹((_ : Int) ≤ 0 → _) ∧ _ ∧ _›
    obtain ⟨_, _, _, hcl⟩ := ‹(_ → _) ∧ (n.toInt < _ → _) ∧ _›
    have h1 := (hy (‹Machine›.State.toInt)).2
    have h2 := hr1 (by have := hcl ⟨by first | (simp; omega) | simp | omega, by first | (simp; omega) | simp | omega⟩; omega)
    simp only [Int64.ofInt_toInt, GoFunc.call1_some, GoM.valueD_pure] at h1 h2
    have hs0 : ‹Machine›.State = 0 := Int64.toInt_inj.1 (by simpa using hst)
    rw [h2, h1, hs0]
    go_norm
    omega
  -- n = 2: the machine adds k twice.
  case vc5 =>
    obtain ⟨hst, hy⟩ := ‹_ ∧ ∀ y : Int, _›
    obtain ⟨_, _, hr2⟩ := ‹((_ : Int) ≤ 0 → _) ∧ _ ∧ _›
    obtain ⟨_, _, _, hcl⟩ := ‹(_ → _) ∧ (n.toInt < _ → _) ∧ _›
    have h1 := (hy (‹Machine›.State.toInt)).2
    have h2 := hr2 (by have := hcl ⟨by first | (simp; omega) | simp | omega, by first | (simp; omega) | simp | omega⟩; omega)
    have h3 := (hy ((GoFunc.call1 ‹Machine›.Step (Int64.ofInt ‹Machine›.State.toInt)).valueD 0).toInt).2
    simp only [Int64.ofInt_toInt, GoFunc.call1_some, GoM.valueD_pure] at h1 h2 h3
    have hs0 : ‹Machine›.State = 0 := Int64.toInt_inj.1 (by simpa using hst)
    have h1' := Int64.toInt_inj.1 h1
    rw [h2, h3, h1', hs0]
    go_norm
    omega
  go_vcs
go_spec CountTo.correct




/-- The program reads the two functions of the slice literal, so the proof
computes them first. -/
theorem Pipeline.correct : Pipeline.spec := by
  intro x
  have h : Pipeline x = pure (2 * (x + 1)) := by
    simp [Pipeline, Slice.get, Slice.ofList, Slice.at!, Slice.size]
  rw [h]
  vcgen
  go_vcs
go_spec Pipeline.correct

/-- `GoMap.get?_ofList` gives the function of a key of the map literal; the
proof splits on the name. -/
theorem ApplyNamed.correct : ApplyNamed.spec := by
  intro name x
  simp [ApplyNamed, GoMap.find, GoMap.has]
  split
  · rename_i h
    rcases h with h | h <;> subst h <;> simp [List.lookup_cons, Bool.beq_eq_decide_eq] <;> vcgen <;> go_vcs
  · vcgen
    go_vcs
go_spec ApplyNamed.correct

/-- The element of `make` is the nil function, whose call panics. -/
theorem CallNil.correct : CallNil.spec := by
  intro x
  have h : CallNil x = throw (.panic "call of a nil function") := by
    simp [CallNil, Slice.make, Slice.get, Slice.at!]; rfl
  rw [h]
  vcgen
go_spec CallNil.correct

end examples.funcfields
