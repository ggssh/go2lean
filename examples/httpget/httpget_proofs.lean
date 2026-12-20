/-
Proofs of the contracts in Httpget.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.httpget.httpget_gen

open Go2Lean Std.WP

namespace examples.httpget

theorem HTTPGetAction.GetProto.correct : HTTPGetAction.GetProto.spec := by
  intro a
  vcgen [HTTPGetAction.GetProto]
  all_goals try (go_norm; omega)
  all_goals (try subst_vars)
  all_goals first
    | contradiction
    | decide
    | (rename_i h1 h2; rw [h1] at h2; exact absurd h2 (by decide))
    | (rename_i h1 h2; rw [h2]; decide)
go_spec HTTPGetAction.GetProto.correct

/-- The result of `GetProto` is "https" if and only if the scheme in lower
case is "https". -/
theorem proto_https (a : HTTPGetAction) (r : GoString)
    (H : (a.Scheme = default → r = GoString.ofList [104, 116, 116, 112]) ∧
      (¬ a.Scheme = default → r = Strings.toLower a.Scheme) ∧
      (a.Scheme = GoString.ofList [72, 84, 84, 80, 83] → r = GoString.ofList [104, 116, 116, 112, 115])) :
    r = GoString.ofList [104, 116, 116, 112, 115] ↔
      Strings.toLower a.Scheme = GoString.ofList [104, 116, 116, 112, 115] := by
  by_cases hs : a.Scheme = default
  · rw [H.1 hs, hs, Strings.toLower_empty]
    decide
  · rw [H.2.1 hs]

theorem HTTPGetAction.GetPort.correct : HTTPGetAction.GetPort.spec := by
  intro a
  have hp : 0 < a.Port ↔ 0 < a.Port.toNat := UInt16.lt_iff_toNat_lt
  vcgen [HTTPGetAction.GetPort]
  all_goals simp only [hp, Go2Lean.natCast_eq_cast] at *
  all_goals first
    | (simp; done)
    | omega
    | (simp at *; omega)
    | (rename_i r H h x _
       have key := proto_https a r H
       simp only [key] at h
       simp_all)
go_spec HTTPGetAction.GetPort.correct

/-- The text has the bytes of the scheme ("http", or the scheme in lower
case), of the port and of the path (issue #125). -/
theorem HTTPGetAction.GetURL.correct : HTTPGetAction.GetURL.spec := by
  intro a
  vcgen [HTTPGetAction.GetURL]
  all_goals go_norm
  all_goals by_cases h : a.Scheme.data.size = 0
  all_goals simp only [h, true_implies, not_true_eq_false, false_implies, not_false_eq_true,
    and_true, true_and] at *
  all_goals (try obtain ⟨hp, -⟩ := ‹_ ∧ _›)
  all_goals (try subst_vars)
  all_goals (try simp only [GoString.ofList, List.size_toArray, List.length_cons, List.length_nil] at *)
  all_goals omega
go_spec HTTPGetAction.GetURL.correct

end examples.httpget
