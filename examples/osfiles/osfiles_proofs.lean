/-
Proofs of the contracts in Osfiles.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.osfiles.osfiles_gen

open Go2Lean Std.WP

namespace examples.osfiles

theorem Exists.correct : Exists.spec := by
  intro name
  go_verify [Exists]
go_spec Exists.correct

theorem Kind.correct : Kind.spec := by
  intro name
  go_verify [Kind]
go_spec Kind.correct

theorem SizeOf.correct : SizeOf.spec := by
  intro name «def»
  go_verify [SizeOf]
go_spec SizeOf.correct

theorem Lines.correct : Lines.spec := by
  intro name
  go_verify [Lines]
go_spec Lines.correct

theorem Opens.correct : Opens.spec := by
  intro name
  go_verify [Opens]
go_spec Opens.correct

theorem ReadLen.correct : ReadLen.spec := by
  intro r
  go_verify [ReadLen]
go_spec ReadLen.correct

theorem Fill.correct : Fill.spec := by
  intro f buf
  go_verify [Fill]
go_spec Fill.correct

theorem Copy.correct : Copy.spec := by
  intro w dst src
  go_verify [Copy]
go_spec Copy.correct

theorem Save.correct : Save.spec := by
  intro w dir name data
  go_verify [Save]
go_spec Save.correct

theorem Tidy.correct : Tidy.spec := by
  intro w name
  go_verify [Tidy]
go_spec Tidy.correct

theorem EnvOr.correct : EnvOr.spec := by
  intro key «def»
  go_verify [EnvOr]
go_spec EnvOr.correct

theorem Export.correct : Export.spec := by
  intro w key value
  go_verify [Export]
go_spec Export.correct

theorem Args.correct : Args.spec := by
  intro w
  go_verify [Args]
go_spec Args.correct

theorem FirstArg.correct : FirstArg.spec := by
  intro «def»
  go_verify [FirstArg]
go_spec FirstArg.correct

theorem Configure.correct : Configure.spec := by
  intro w
  go_verify [Configure]
go_spec Configure.correct

theorem NewLogger.correct : NewLogger.spec := by
  intro w «prefix»
  go_verify [NewLogger]
go_spec NewLogger.correct

theorem Warn.correct : Warn.spec := by
  intro l msg
  go_verify [Warn]
go_spec Warn.correct

theorem Positive.correct : Positive.spec := by
  intro l n
  go_verify [Positive]
go_spec Positive.correct

theorem Nonzero.correct : Nonzero.spec := by
  intro l n
  go_verify [Nonzero]
go_spec Nonzero.correct

theorem Cache.Warm.correct : Cache.Warm.spec := by
  intro c
  go_verify [Cache.Warm]
go_spec Cache.Warm.correct

theorem Cache.WarmTwice.correct : Cache.WarmTwice.spec := by
  intro c
  go_verify [Cache.WarmTwice]
go_spec Cache.WarmTwice.correct

theorem Retry.correct : Retry.spec := by
  intro name
  go_verify [Retry]
go_spec Retry.correct

theorem ReadN.correct : ReadN.spec := by
  intro r buf n
  go_verify [ReadN]
go_spec ReadN.correct

theorem FreshFlags.correct : FreshFlags.spec := by
  intro name i
  vcgen [FreshFlags]
  all_goals simp_all [Std.flagLookup, show (default : Slice (GoString × Flag)).data = #[] from rfl, show (default : Slice GoString).data = #[] from rfl, Slice.size]
go_spec FreshFlags.correct

theorem FlagInfo.correct : FlagInfo.spec := by
  intro fs name i
  cases fs <;> vcgen [FlagInfo]
  all_goals simp_all [Slice.size]
  intro h hi
  rw [Array.getElem?_eq_none (by change _ ≤ i.toInt.toNat; omega)]
  rfl
go_spec FlagInfo.correct

theorem FlagArgs.correct : FlagArgs.spec := by
  intro fs
  go_verify [FlagArgs]
go_spec FlagArgs.correct

theorem EmptyFlags.correct : EmptyFlags.spec := by
  intro name
  vcgen [EmptyFlags]
  all_goals simp_all [Std.flagLookup, show (default : Slice (GoString × Flag)).data = #[] from rfl, show (default : Slice GoString).data = #[] from rfl, Slice.size]
go_spec EmptyFlags.correct

theorem FlagDetails.correct : FlagDetails.spec := by
  intro fs key
  go_verify [FlagDetails]
go_spec FlagDetails.correct

theorem FreshLookup.correct : FreshLookup.spec := by
  intro name key
  vcgen [FreshLookup]
  all_goals simp_all [Std.flagLookup, show (default : Slice (GoString × Flag)).data = #[] from rfl]
go_spec FreshLookup.correct

end examples.osfiles
