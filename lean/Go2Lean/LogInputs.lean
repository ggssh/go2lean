/-
Logger inputs and output outcomes, and the package flag set (#139, #462).
A logger handle has no identity or mutable fields in the output model.
Every getter consumes a new input, including after a setter and through
an alias of the same logger. The model assumes a non-nil receiver and
a non-nil flag.CommandLine. Writer represents only an opaque output sink.
-/
import Go2Lean.Os

open Std.WP

namespace Go2Lean

opaque loggerFlagsAt : Nat → Int32 := fun k => placeholderAt "loggerFlagsAt" k fun _ => 0
opaque loggerPrefixAt : Nat → GoString := fun k => placeholderAt "loggerPrefixAt" k fun _ => default
opaque loggerWriterAt : Nat → Writer := fun k => placeholderAt "loggerWriterAt" k fun _ => default
opaque flagNamesAt : Nat → Slice GoString := fun k => placeholderAt "flagNamesAt" k fun _ => default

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

/-! ## Logging outcomes

[Go 1.24.11, Logger methods](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L259-L318)
and [package functions](https://github.com/golang/go/blob/go1.24.11/src/log/log.go#L388-L447).

Status: havoc. The formatting and the call to Write can stop execution,
even for Fatal and Panic, which only exit or panic themselves after output.
Ordinary Write errors are ignored. Each call uses a fresh input. As with
opaque writers, mutations by user code must be unobservable to the caller.
-/

inductive LogAction where
  | print
  | fatal
  | panic

opaque logAbortAt : Nat → Option GoError :=
  fun k => placeholderAt "logAbortAt" k fun _ => none

opaque logPanicAt : Nat → String :=
  fun k => placeholderAt "logPanicAt" k fun _ => logPanicMessage

private def logAt (action : LogAction) (k : Nat) : GoIO Unit :=
  match logAbortAt k with
  | some e => throw e
  | none =>
    match action with
    | .print => pure ()
    | .fatal => throw (.exit 1)
    | .panic => throw (.panic (logPanicAt k))

def logOutput (action : LogAction) : GoIO Unit := do
  logAt action (← World.fresh)

theorem logOutput_run (action : LogAction) (w : World) :
    (logOutput action).run w =
      match logAbortAt w.tick with
      | some e => .error e
      | none =>
        match action with
        | .print => .ok ((), { tick := w.tick + 1 })
        | .fatal => .error (.exit 1)
        | .panic => .error (.panic (logPanicAt w.tick)) := by
  change (logAt action w.tick).run { tick := w.tick + 1 } = _
  unfold logAt
  split <;> cases action <;> rfl

@[spec] theorem logOutput_spec (action : LogAction) :
    ⦃ fun _ => True ⦄ logOutput action
    ⦃ fun _ _ => action = .print; fun _ => True ⦄ := by
  cases action <;> vcgen [logOutput, logAt, World.fresh]

@[spec] def loggerPrintResult (_l : Logger) (_args : List FmtArg) : GoIO Unit :=
  logOutput .print
@[spec] def loggerPrintlnResult (_l : Logger) (_args : List FmtArg) : GoIO Unit :=
  logOutput .print
@[spec] def loggerPrintfResult (_l : Logger) (_format : GoString) (_args : List FmtArg) : GoIO Unit :=
  logOutput .print

@[spec] def loggerFatalResult (_l : Logger) (_args : List FmtArg) : GoIO Unit :=
  logOutput .fatal
@[spec] def loggerFatallnResult (_l : Logger) (_args : List FmtArg) : GoIO Unit :=
  logOutput .fatal
@[spec] def loggerFatalfResult (_l : Logger) (_format : GoString) (_args : List FmtArg) : GoIO Unit :=
  logOutput .fatal

@[spec] def loggerPanicResult (_l : Logger) (_args : List FmtArg) : GoIO Unit :=
  logOutput .panic
@[spec] def loggerPaniclnResult (_l : Logger) (_args : List FmtArg) : GoIO Unit :=
  logOutput .panic
@[spec] def loggerPanicfResult (_l : Logger) (_format : GoString) (_args : List FmtArg) : GoIO Unit :=
  logOutput .panic

@[spec] def logPrintResult (_args : List FmtArg) : GoIO Unit :=
  logOutput .print
@[spec] def logPrintlnResult (_args : List FmtArg) : GoIO Unit :=
  logOutput .print
@[spec] def logPrintfResult (_format : GoString) (_args : List FmtArg) : GoIO Unit :=
  logOutput .print

@[spec] def logFatalResult (_args : List FmtArg) : GoIO Unit :=
  logOutput .fatal
@[spec] def logFatallnResult (_args : List FmtArg) : GoIO Unit :=
  logOutput .fatal
@[spec] def logFatalfResult (_format : GoString) (_args : List FmtArg) : GoIO Unit :=
  logOutput .fatal

@[spec] def logPanicResult (_args : List FmtArg) : GoIO Unit :=
  logOutput .panic
@[spec] def logPaniclnResult (_args : List FmtArg) : GoIO Unit :=
  logOutput .panic
@[spec] def logPanicfResult (_format : GoString) (_args : List FmtArg) : GoIO Unit :=
  logOutput .panic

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
