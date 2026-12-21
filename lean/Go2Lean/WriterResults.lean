/-
Results of calls on opaque writers (#139, #455). These models require the
same count assumption for Writer.Write as State.lean. A call may panic or
exit, including during formatting. As with the other opaque inputs, calls
are assumed to terminate and to have no side effects observable through
other program values. Keep concrete buffers and readers on their own
stateful paths. A callback that can change modeled state needs a separate
model or rejection by the translator.
-/
import Go2Lean.State
import Go2Lean.Funcs

open Std.WP

namespace Go2Lean.Std

/-- A writer or a formatting method may stop the program before returning. -/
opaque writerStop : Nat → Writer → Option GoError :=
  fun k _ => placeholderAt "writerStop" k fun _ => none

/-- An opaque write of n bytes. Preserve the writer's own error even on
a short write. Only the caller, for example the copy loop of io.Copy,
can substitute io.ErrShortWrite. -/
def writeAt (k : Nat) (w : Writer) (n : Nat) : GoM (Int64 × Option Err) :=
  match writerStop k w with
  | some e => throw e
  | none => pure (Int64.ofNat (min (writerCount k w n) n), writerError k w)

/-- Go io.Writer.Write. Status: havoc under the writer count assumption.
[Go 1.24.11, src/io/io.go:90–101](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L90-L101) -/
def writerWriteResult (w : Writer) (p : Slice UInt8) : GoIO (Int64 × Option Err) := do
  let k ← World.fresh
  writeAt k w p.size

@[spec] theorem writerWriteResult_spec (w : Writer) (p : Slice UInt8) :
    ⦃ fun _ => True ⦄ writerWriteResult w p
    ⦃ fun (n, _) _ => 0 ≤ n.toInt ∧ n.toInt ≤ p.size; fun _ => True ⦄ := by
  vcgen [writerWriteResult, World.fresh, writeAt]
  rename_i world _
  have hm := Nat.min_le_right (writerCount world.tick w p.data.size) p.data.size
  rw [toInt_ofNat_lt _ (Nat.lt_of_le_of_lt hm p.size_lt)]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hm⟩

/-- Formatting can call user code, so its byte length is a fresh input.
Use a slice to bound the size only on a normal return. -/
opaque formattedBytes : Nat → GoString → List FmtArg → Slice UInt8 :=
  fun k _ _ => placeholderAt "formattedBytes" k fun _ => default

/-- Go fmt.Fprintf calls Write once, even for empty formatted output.
Status: havoc for formatting and the writer.
[Go 1.24.11, src/fmt/print.go:222–228](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L222-L228) -/
def fmtFprintfResult (w : Writer) (format : GoString) (args : List FmtArg) :
    GoIO (Int64 × Option Err) := do
  let k ← World.fresh
  writeAt k w (formattedBytes k format args).size

@[spec] theorem fmtFprintfResult_spec (w : Writer) (format : GoString) (args : List FmtArg) :
    ⦃ fun _ => True ⦄ fmtFprintfResult w format args
    ⦃ fun (n, _) _ => 0 ≤ n.toInt; fun _ => True ⦄ := by
  vcgen [fmtFprintfResult, World.fresh, writeAt]
  rename_i world _
  let p := formattedBytes world.tick format args
  have hm := Nat.min_le_right (writerCount world.tick w p.data.size) p.data.size
  rw [toInt_ofNat_lt _ (Nat.lt_of_le_of_lt hm p.size_lt)]
  omega

/-- Nonempty argument lists can invoke user formatting methods. Keep the
two spacing rules distinct, and give each call a fresh formatting result.
A variadic slice is represented by one opaque argument, even when empty. -/
opaque printedOperands : Nat → Bool → List FmtArg → Slice UInt8 :=
  fun k _ _ => placeholderAt "printedOperands" k fun _ => default

/-- With no operands, Fprint still calls Write on an empty buffer, and
Fprintln calls it on a single newline.
[Go 1.24.11, src/fmt/print.go:1200–1223](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L1200-L1223) -/
def printedBytes (k : Nat) (newline : Bool) (args : List FmtArg) : Slice UInt8 :=
  match args with
  | [] => if newline then Slice.ofList [10] else default
  | _ :: _ => printedOperands k newline args

/-- Go fmt.Fprint. Status: havoc for formatting and the writer, with
exact buffer length for a call without operands.
[Go 1.24.11, src/fmt/print.go:257–266](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L257-L266) -/
def fmtFprintResult (w : Writer) (args : List FmtArg) : GoIO (Int64 × Option Err) := do
  let k ← World.fresh
  writeAt k w (printedBytes k false args).size

/-- Go fmt.Fprintln. Status: havoc for formatting and the writer, with
exact buffer length for a call without operands.
[Go 1.24.11, src/fmt/print.go:299–308](https://github.com/golang/go/blob/go1.24.11/src/fmt/print.go#L299-L308) -/
def fmtFprintlnResult (w : Writer) (args : List FmtArg) : GoIO (Int64 × Option Err) := do
  let k ← World.fresh
  writeAt k w (printedBytes k true args).size

private theorem printedCount (k : Nat) (w : Writer) (newline : Bool) (args : List FmtArg) :
    let p := printedBytes k newline args
    let n := Int64.ofNat (min (writerCount k w p.size) p.size)
    0 ≤ n.toInt ∧ (args = [] → n.toInt ≤ if newline then 1 else 0) := by
  intro p n
  have hm := Nat.min_le_right (writerCount k w p.size) p.size
  unfold n
  rw [toInt_ofNat_lt _ (Nat.lt_of_le_of_lt hm p.size_lt)]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  intro h
  have hp : (p.size : Int) = if newline then 1 else 0 := by
    subst args
    cases newline <;> rfl
  rw [← hp]
  exact Int.ofNat_le.mpr hm

@[spec] theorem fmtFprintResult_spec (w : Writer) (args : List FmtArg) :
    ⦃ fun _ => True ⦄ fmtFprintResult w args
    ⦃ fun (n, _) _ => 0 ≤ n.toInt ∧ (args = [] → n.toInt = 0); fun _ => True ⦄ := by
  vcgen [fmtFprintResult, World.fresh, writeAt]
  rename_i world _
  have ⟨lo, hi⟩ := printedCount world.tick w false args
  exact ⟨lo, fun h => Int.le_antisymm (hi h) lo⟩

@[spec] theorem fmtFprintlnResult_spec (w : Writer) (args : List FmtArg) :
    ⦃ fun _ => True ⦄ fmtFprintlnResult w args
    ⦃ fun (n, _) _ => 0 ≤ n.toInt ∧ (args = [] → n.toInt ≤ 1); fun _ => True ⦄ := by
  vcgen [fmtFprintlnResult, World.fresh, writeAt]
  rename_i world _
  exact printedCount world.tick w true args

/-- Go io.Copy may delegate to WriterTo or ReaderFrom. Even in the
fallback loop, written += int64(nw) can wrap. Keep the full signed range,
the error (including after a partial transfer), and exceptional exits.
Status: havoc for the entire call.
[Go 1.24.11, src/io/io.go:386–455](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L386-L455) -/
opaque copyOutcome : Nat → Writer → Reader → GoM (Int64 × Option Err) :=
  fun k _ _ => placeholderAt "copyOutcome" k fun _ => .ok (0, none)

@[spec] theorem copyOutcome_spec (k : Nat) (w : Writer) (r : Reader) :
    ⦃ True ⦄ copyOutcome k w r ⦃ fun _ => True; fun _ => True ⦄ :=
  GoM.triple_true _

def ioCopyResult (w : Writer) (r : Reader) : GoIO (Int64 × Option Err) := do
  let k ← World.fresh
  copyOutcome k w r

@[spec] theorem ioCopyResult_spec (w : Writer) (r : Reader) :
    ⦃ fun _ => True ⦄ ioCopyResult w r ⦃ fun _ _ => True; fun _ => True ⦄ := by
  vcgen [ioCopyResult, World.fresh]

/-- Go io.WriteString can call a separate StringWriter method. Its
interface does not state the Writer.Write count rule. Status: havoc.
[Go 1.24.11, src/io/io.go:305–319](https://github.com/golang/go/blob/go1.24.11/src/io/io.go#L305-L319) -/
opaque writeStringOutcome : Nat → Writer → GoString → GoM (Int64 × Option Err) :=
  fun k _ _ => placeholderAt "writeStringOutcome" k fun _ => .ok (0, none)

@[spec] theorem writeStringOutcome_spec (k : Nat) (w : Writer) (s : GoString) :
    ⦃ True ⦄ writeStringOutcome k w s ⦃ fun _ => True; fun _ => True ⦄ :=
  GoM.triple_true _

def writerWriteStringResult (w : Writer) (s : GoString) : GoIO (Int64 × Option Err) := do
  let k ← World.fresh
  writeStringOutcome k w s

@[spec] theorem writerWriteStringResult_spec (w : Writer) (s : GoString) :
    ⦃ fun _ => True ⦄ writerWriteStringResult w s ⦃ fun _ _ => True; fun _ => True ⦄ := by
  vcgen [writerWriteStringResult, World.fresh]

/-- One tick per opaque call, including zero-length writes. A panic or
exit is propagated without producing a return value or an output world. -/
def finishOutput (k : Nat) (o : GoM (Int64 × Option Err)) :
    GoM ((Int64 × Option Err) × World) :=
  match o with
  | .ok a => .ok (a, { tick := k + 1 })
  | .error e => .error e

theorem writerWriteResult_run (w : Writer) (p : Slice UInt8) (k : Nat) :
    (writerWriteResult w p).run { tick := k } = finishOutput k (writeAt k w p.size) := by
  change (do let a ← writeAt k w p.size; pure (a, ({ tick := k + 1 } : World))) = _
  cases writeAt k w p.size <;> rfl

theorem fmtFprintfResult_run (w : Writer) (format : GoString) (args : List FmtArg) (k : Nat) :
    (fmtFprintfResult w format args).run { tick := k } =
      finishOutput k (writeAt k w (formattedBytes k format args).size) := by
  change (do let a ← writeAt k w (formattedBytes k format args).size; pure (a, ({ tick := k + 1 } : World))) = _
  cases writeAt k w (formattedBytes k format args).size <;> rfl

theorem fmtFprintResult_run (w : Writer) (args : List FmtArg) (k : Nat) :
    (fmtFprintResult w args).run { tick := k } =
      finishOutput k (writeAt k w (printedBytes k false args).size) := by
  change (do let a ← writeAt k w (printedBytes k false args).size; pure (a, ({ tick := k + 1 } : World))) = _
  cases writeAt k w (printedBytes k false args).size <;> rfl

theorem fmtFprintlnResult_run (w : Writer) (args : List FmtArg) (k : Nat) :
    (fmtFprintlnResult w args).run { tick := k } =
      finishOutput k (writeAt k w (printedBytes k true args).size) := by
  change (do let a ← writeAt k w (printedBytes k true args).size; pure (a, ({ tick := k + 1 } : World))) = _
  cases writeAt k w (printedBytes k true args).size <;> rfl

theorem ioCopyResult_run (w : Writer) (r : Reader) (k : Nat) :
    (ioCopyResult w r).run { tick := k } = finishOutput k (copyOutcome k w r) := by
  change (do let a ← copyOutcome k w r; pure (a, ({ tick := k + 1 } : World))) = _
  cases copyOutcome k w r <;> rfl

theorem writerWriteStringResult_run (w : Writer) (s : GoString) (k : Nat) :
    (writerWriteStringResult w s).run { tick := k } = finishOutput k (writeStringOutcome k w s) := by
  change (do let a ← writeStringOutcome k w s; pure (a, ({ tick := k + 1 } : World))) = _
  cases writeStringOutcome k w s <;> rfl

end Go2Lean.Std
