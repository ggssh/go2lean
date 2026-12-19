/-
Proofs of the contracts in Floats.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.floats.floats_gen

open Go2Lean Std.WP

namespace examples.floats

theorem Celsius.Fahrenheit.correct : Celsius.Fahrenheit.spec := by
  intro c
  go_verify [Celsius.Fahrenheit]
go_spec Celsius.Fahrenheit.correct

theorem Dist.correct : Dist.spec := by
  intro a b
  go_verify [Dist]
go_spec Dist.correct

theorem Mean.correct : Mean.spec := by
  intro xs
  go_verify [Mean]
go_spec Mean.correct

theorem Percent.correct : Percent.spec := by
  intro part total
  go_verify [Percent]
go_spec Percent.correct

theorem Classify.correct : Classify.spec := by
  intro x
  go_verify [Classify]
go_spec Classify.correct

theorem Round.correct : Round.spec := by
  intro x
  go_verify [Round]
go_spec Round.correct

theorem Clamp.correct : Clamp.spec := by
  intro x lo hi
  go_verify [Clamp]
go_spec Clamp.correct

theorem NaNToZero.correct : NaNToZero.spec := by
  intro x
  go_verify [NaNToZero]
go_spec NaNToZero.correct

theorem Halve.correct : Halve.spec := by
  intro x
  go_verify [Halve]
go_spec Halve.correct

theorem Widen.correct : Widen.spec := by
  intro x
  go_verify [Widen]
go_spec Widen.correct

theorem Narrow.correct : Narrow.spec := by
  intro x
  go_verify [Narrow]
go_spec Narrow.correct

theorem Scale.correct : Scale.spec := by
  intro x n
  go_verify [Scale]
go_spec Scale.correct

theorem Format.correct : Format.spec := by
  intro x
  go_verify [Format]
go_spec Format.correct

theorem Limits.correct : Limits.spec := by
  intro sign
  go_verify [Limits]
go_spec Limits.correct

theorem Total.correct : Total.spec := by
  intro xs n
  go_verify [Total]
go_spec Total.correct

theorem Trunc.correct : Trunc.spec := by
  intro x
  go_verify [Trunc]
go_spec Trunc.correct

theorem RoundHalf.correct : RoundHalf.spec := by
  intro x
  go_verify [RoundHalf]
go_spec RoundHalf.correct

theorem Remainder.correct : Remainder.spec := by
  intro x y
  go_verify [Remainder]
go_spec Remainder.correct

theorem Larger.correct : Larger.spec := by
  intro x y
  go_verify [Larger]
go_spec Larger.correct

theorem Smaller.correct : Smaller.spec := by
  intro x y
  go_verify [Smaller]
go_spec Smaller.correct

theorem ClampInt.correct : ClampInt.spec := by
  intro n
  go_verify [ClampInt]
go_spec ClampInt.correct

theorem Big.correct : Big.spec := by
  intro n
  go_verify [Big]
go_spec Big.correct

theorem Bits.correct : Bits.spec := by
  intro x
  go_verify [Bits]
go_spec Bits.correct

theorem FromBits.correct : FromBits.spec := by
  intro b
  go_verify [FromBits]
go_spec FromBits.correct

theorem Bits32.correct : Bits32.spec := by
  intro x
  go_verify [Bits32]
go_spec Bits32.correct

theorem FromBits32.correct : FromBits32.spec := by
  intro b
  go_verify [FromBits32]
go_spec FromBits32.correct

theorem Negative.correct : Negative.spec := by
  intro x
  go_verify [Negative]
go_spec Negative.correct

theorem WithSign.correct : WithSign.spec := by
  intro x s
  go_verify [WithSign]
go_spec WithSign.correct

theorem Split.correct : Split.spec := by
  intro x
  go_verify [Split]
go_spec Split.correct

theorem TimesPow2.correct : TimesPow2.spec := by
  intro x n
  go_verify [TimesPow2]
go_spec TimesPow2.correct

theorem Parts.correct : Parts.spec := by
  intro x
  go_verify [Parts]
go_spec Parts.correct

theorem Next.correct : Next.spec := by
  intro x y
  go_verify [Next]
go_spec Next.correct

theorem Excess.correct : Excess.spec := by
  intro x y
  go_verify [Excess]
go_spec Excess.correct

theorem Exponent.correct : Exponent.spec := by
  intro x
  go_verify [Exponent]
go_spec Exponent.correct

theorem Rem.correct : Rem.spec := by
  intro x y
  go_verify [Rem]
go_spec Rem.correct

theorem MulAdd.correct : MulAdd.spec := by
  intro x y z
  go_verify [MulAdd]
go_spec MulAdd.correct

end examples.floats
