/-
Proofs of the contracts of package funcnil.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.funcnil.funcnil_gen

open Go2Lean Std.WP

namespace examples.funcnil

theorem double.correct : double.spec := by
  intro x
  go_verify [double]
go_spec double.correct

theorem inc.correct : inc.spec := by
  intro x
  go_verify [inc]
go_spec inc.correct

theorem Pipeline.correct : Pipeline.spec := by
  intro x usePre usePost
  go_verify [Pipeline, double, inc]
go_spec Pipeline.correct

theorem OrDefault.correct : OrDefault.spec := by
  intro set x
  go_verify [OrDefault, double, inc]
go_spec OrDefault.correct

-- The value of a key of the literal: the key 1, the key 2, the key 3 with the
-- value nil, and a key that the map does not have (the default is nil).
theorem Lookup.correct : Lookup.spec := by
  intro k x
  simp only [Lookup, GoMap.find]
  by_cases h1 : k = 1
  · subst h1
    simp [List.lookup_cons, Bool.beq_eq_decide_eq]
    go_verify [double]
  · by_cases h2 : k = 2
    · subst h2
      simp [List.lookup_cons, Bool.beq_eq_decide_eq]
      go_verify [inc]
    · by_cases h3 : k = 3
      · subst h3
        simp [List.lookup_cons, Bool.beq_eq_decide_eq]
        go_verify []
      · simp [List.lookup_cons, Bool.beq_eq_decide_eq, h1, h2, h3]
        go_verify []
go_spec Lookup.correct

theorem Count.correct : Count.spec := by
  go_verify [Count]
go_spec Count.correct

theorem Reset.correct : Reset.spec := by
  go_verify [Reset, double, inc]
go_spec Reset.correct

theorem Adder.Add.correct : Adder.Add.spec := by
  intro a x
  go_verify [Adder.Add]
go_spec Adder.Add.correct

theorem Method.correct : Method.spec := by
  intro k x
  go_verify [Method, Adder.Add]
go_spec Method.correct

theorem CallNil.correct : CallNil.spec := by
  intro x
  go_verify [CallNil, double, inc]
go_spec CallNil.correct

end examples.funcnil
