/-
One record written by encoding/csv.NewWriter to a fresh, exclusively
owned bytes.Buffer, as in pflag's writeAsCSV. Use the default comma and
UseCRLF=false, call Write once and Flush, then inspect the buffer. No
intermediate reads, writer aliases, custom sinks or configuration changes.
The default delimiter is valid and bytes.Buffer does not return an error.
As elsewhere, allocation failure is outside the model. The encoded record
must fit a signed 64-bit length.
-/
import Go2Lean.Strings
import Go2Lean.Slices

open Std.WP

namespace Go2Lean.Csv

/-- Go quotes the Postgres end marker, but does not quote an empty field.
A prefix matching a UTF-8 encoding of a space is equivalent to decoding
the first rune and testing unicode.IsSpace. Invalid leading bytes decode
to U+FFFD, which is not a space.
[Go 1.24.11, encoding/csv/writer.go:160–184](https://github.com/golang/go/blob/go1.24.11/src/encoding/csv/writer.go#L160-L184) -/
def needsQuotes (bs : List UInt8) : Bool :=
  bs == [92, 46] || bs.any (fun b => b == 44 || b == 34 || b == 13 || b == 10) ||
    Strings.spaceEncs.any (fun enc => enc.isPrefixOf bs)

/-- Double quotation marks. Keep CR and LF, even inside a CRLF pair. -/
def writeField (s : GoString) : List UInt8 :=
  let bs := s.data.toList
  if needsQuotes bs then
    34 :: bs.flatMap (fun b => if b == 34 then [34, 34] else [b]) ++ [34]
  else bs

theorem writeField_length (s : GoString) : (writeField s).length ≤ 2 * s.size + 2 := by
  have hl (bs : List UInt8) :
      (bs.flatMap fun b => if b == 34 then [34, 34] else [b]).length ≤ 2 * bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  have h := hl s.data.toList
  unfold writeField
  dsimp only
  split <;> simp only [List.length_cons, List.length_append, List.length_nil,
    Array.length_toList, GoString.size] at * <;> omega

def writeBody (fields : List GoString) : List UInt8 :=
  [44].intercalate (fields.map writeField)

/-- Write always terminates the record, even when there are zero fields. -/
def writeRecord (fields : List GoString) : List UInt8 :=
  writeBody fields ++ [10]

/-- Count at most two bytes per input byte, two surrounding quotes per
field, the separators and the final LF. -/
theorem writeRecord_length (fields : List GoString) :
    (writeRecord fields).length ≤ 2 * Strings.sizes fields + 3 * fields.length + 1 := by
  have hl : ((fields.map writeField).map List.length).sum ≤
      2 * Strings.sizes fields + 2 * fields.length := by
    induction fields with
    | nil => simp [Strings.sizes]
    | cons s rest ih =>
      have := writeField_length s
      simp only [Strings.sizes, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  simp only [writeRecord, writeBody, List.length_append, Strings.length_intercalate,
    List.length_map, List.length_cons, List.length_nil]
  omega

/-- pflag removes exactly the final newline, leaving embedded LF intact. -/
theorem trim_record (fields : List GoString) (out : GoString)
    (h : out.data.toList = writeRecord fields) :
    (Strings.trimSuffix out (GoString.ofList [10])).data.toList = writeBody fields := by
  have hs : Strings.hasSuffix out (GoString.ofList [10]) = true :=
    (Strings.hasSuffix_iff _ _).mpr ⟨writeBody fields, h⟩
  exact List.append_cancel_right (((Strings.trimSuffix_spec _ _).1 hs).trans h)

end Go2Lean.Csv

namespace Go2Lean.Std

/-- Default csv.Writer.Write followed by Flush on an empty bytes.Buffer.
Status: exact under the ownership, configuration and size conditions above.
[Go 1.24.11, encoding/csv/writer.go:39–127](https://github.com/golang/go/blob/go1.24.11/src/encoding/csv/writer.go#L39-L127) -/
def csvWrite (fields : Slice GoString) : GoM GoString :=
  let bytes := Csv.writeRecord fields.data.toList
  if bytes.length < 2 ^ 63 then pure (GoString.ofBytes bytes)
  else throw (.panic "bytes.Buffer: too large")

@[spec] theorem csvWrite_spec (fields : Slice GoString) :
    ⦃ 2 * Strings.sizes fields.data.toList + 3 * fields.size + 1 < 2 ^ 63 ⦄ csvWrite fields
    ⦃ fun out => out.data.toList = Csv.writeRecord fields.data.toList ∧
      (Strings.trimSuffix out (GoString.ofList [10])).data.toList = Csv.writeBody fields.data.toList ⦄ := by
  apply triple_of
  intro hp
  have h := Csv.writeRecord_length fields.data.toList
  have fit : (Csv.writeRecord fields.data.toList).length < 2 ^ 63 := Nat.lt_of_le_of_lt h hp
  have exactBytes := GoString.ofBytes_data fit
  refine ⟨_, ?_, exactBytes, Csv.trim_record _ _ exactBytes⟩
  simp only [csvWrite, fit, ite_true]

end Go2Lean.Std
