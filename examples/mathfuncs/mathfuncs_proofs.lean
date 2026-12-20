/-
Proofs of the contracts in Mathfuncs.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.mathfuncs.mathfuncs_gen

open Go2Lean Std.WP

namespace examples.mathfuncs

theorem Compound.correct : Compound.spec := by
  intro principal rate years
  go_verify [Compound]
go_spec Compound.correct

theorem Decibels.correct : Decibels.spec := by
  intro ratio
  go_verify [Decibels]
go_spec Decibels.correct

theorem Bits.correct : Bits.spec := by
  intro n
  go_verify [Bits]
go_spec Bits.correct

theorem Growth.correct : Growth.spec := by
  intro x
  go_verify [Growth]
go_spec Growth.correct

theorem UnitPoint.correct : UnitPoint.spec := by
  intro x
  go_verify [UnitPoint]
go_spec UnitPoint.correct

theorem CubeRoot.correct : CubeRoot.spec := by
  intro x
  go_verify [CubeRoot]
go_spec CubeRoot.correct

theorem Distance.correct : Distance.spec := by
  intro x y
  go_verify [Distance]
go_spec Distance.correct

theorem Polar.correct : Polar.spec := by
  intro x y
  go_verify [Polar]
go_spec Polar.correct

theorem Angles.correct : Angles.spec := by
  intro x
  go_verify [Angles]
go_spec Angles.correct

theorem Hyperbolic.correct : Hyperbolic.spec := by
  intro x
  go_verify [Hyperbolic]
go_spec Hyperbolic.correct

theorem Interest.correct : Interest.spec := by
  intro x
  go_verify [Interest]
go_spec Interest.correct

theorem Normal.correct : Normal.spec := by
  intro x
  go_verify [Normal]
go_spec Normal.correct

theorem Scale.correct : Scale.spec := by
  intro x n
  go_verify [Scale]
go_spec Scale.correct

theorem Step32.correct : Step32.spec := by
  intro x y
  go_verify [Step32]
go_spec Step32.correct

theorem Special.correct : Special.spec := by
  intro x n
  vcgen [Special]
  all_goals rfl
go_spec Special.correct

theorem SpecialCount.correct : SpecialCount.spec := by
  intro x n
  go_verify [SpecialCount]
go_spec SpecialCount.correct

end examples.mathfuncs
