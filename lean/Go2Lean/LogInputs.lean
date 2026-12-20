/-
Getter models for the logger and the package flag set (#139).
A logger handle has no identity or mutable fields in the output model.
Every getter consumes a new input, including after a setter and through
an alias of the same logger. The model assumes a non-nil receiver and
a non-nil flag.CommandLine. Writer represents only an opaque output sink.
-/
import Go2Lean.Os

open Std.WP

namespace Go2Lean

opaque loggerFlagsAt : Nat → Int32 := fun _ => placeholder "loggerFlagsAt" fun _ => 0
opaque loggerPrefixAt : Nat → GoString := fun _ => placeholder "loggerPrefixAt" fun _ => default
opaque loggerWriterAt : Nat → Writer := fun _ => placeholder "loggerWriterAt" fun _ => default
opaque flagNamesAt : Nat → Slice GoString := fun _ => placeholder "flagNamesAt" fun _ => default

namespace Std

/-- [Go 1.24.11, log.Logger.Flags](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L320-L330).
Status: havoc within the signed 32-bit range of the atomic flag word. -/
def loggerFlags (_l : Logger) : GoIO Int64 := do
  return (loggerFlagsAt (← World.fresh)).toInt64

theorem loggerFlags_run (l : Logger) (w : World) :
    (loggerFlags l).run w = .ok ((loggerFlagsAt w.tick).toInt64, {tick := w.tick + 1}) := rfl

@[spec] theorem loggerFlags_spec (l : Logger) :
    ⦃ fun _ => True ⦄ loggerFlags l
    ⦃ fun v _ => -(2^31) ≤ v.toInt ∧ v.toInt < 2^31 ⦄ := by
  vcgen [loggerFlags, World.fresh]
  all_goals simp only [Int32.toInt_toInt64]
  · exact Int32.le_toInt _
  · exact Int32.toInt_lt _

/-- [Go 1.24.11, log.Logger.Prefix](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L332-L338).
Status: havoc. The prefix may have changed since the previous input. -/
def loggerPrefix (_l : Logger) : GoIO GoString := do
  return loggerPrefixAt (← World.fresh)

theorem loggerPrefix_run (l : Logger) (w : World) :
    (loggerPrefix l).run w = .ok (loggerPrefixAt w.tick, {tick := w.tick + 1}) := rfl

@[spec] theorem loggerPrefix_spec (l : Logger) :
    ⦃ fun _ => True ⦄ loggerPrefix l ⦃ fun _ _ => True ⦄ := by
  vcgen [loggerPrefix, World.fresh]

/-- [Go 1.24.11, log.Logger.Writer](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L345-L350).
Status: havoc. No dynamic type, identity or nil tests are supported. -/
def loggerWriter (_l : Logger) : GoIO Writer := do
  return loggerWriterAt (← World.fresh)

theorem loggerWriter_run (l : Logger) (w : World) :
    (loggerWriter l).run w = .ok (loggerWriterAt w.tick, {tick := w.tick + 1}) := rfl

@[spec] theorem loggerWriter_spec (l : Logger) :
    ⦃ fun _ => True ⦄ loggerWriter l ⦃ fun _ _ => True ⦄ := by
  vcgen [loggerWriter, World.fresh]

/-- [Go 1.24.11, log.Flags](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L359-L361).
Status: havoc, like the method on the standard logger. -/
def logFlags : GoIO Int64 := loggerFlags {}

@[spec] theorem logFlags_spec :
    ⦃ fun _ => True ⦄ logFlags ⦃ fun v _ => -(2^31) ≤ v.toInt ∧ v.toInt < 2^31 ⦄ :=
  loggerFlags_spec {}

/-- [Go 1.24.11, log.Prefix](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L370-L372).
Status: havoc. -/
def logPrefix : GoIO GoString := loggerPrefix {}

@[spec] theorem logPrefix_spec :
    ⦃ fun _ => True ⦄ logPrefix ⦃ fun _ _ => True ⦄ := loggerPrefix_spec {}

/-- [Go 1.24.11, log.Writer](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L380-L382).
Status: havoc, subject to the same restrictions as `loggerWriter`. -/
def logWriter : GoIO Writer := loggerWriter {}

@[spec] theorem logWriter_spec :
    ⦃ fun _ => True ⦄ logWriter ⦃ fun _ _ => True ⦄ := loggerWriter_spec {}

/-- [Go 1.24.11, flag.NFlag](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L711-L715).
Status: havoc. Count explicitly set names, independent of the positional args. -/
def flagNFlag : GoIO Int64 := do
  return (flagNamesAt (← World.fresh)).len

theorem flagNFlag_run (w : World) :
    (flagNFlag).run w = .ok ((flagNamesAt w.tick).len, {tick := w.tick + 1}) := rfl

@[spec] theorem flagNFlag_spec :
    ⦃ fun _ => True ⦄ flagNFlag ⦃ fun n _ => 0 ≤ n.toInt ⦄ := by
  vcgen [flagNFlag, World.fresh]
  simp

end Std
end Go2Lean
