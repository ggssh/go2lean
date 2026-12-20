/-
The first Read of encoding/csv.NewReader on a fresh strings.Reader or
bytes.Reader (#605). The default dialect has comma separators, strict
quotes, no comment rune and no whitespace trimming. Input is known and
cannot fail with an I/O error. The caller may inspect the returned fields,
whether the error is nil and whether it equals io.EOF. ParseError details,
subsequent reads, reader position, field positions and custom settings are
outside this model. In particular, pflag's readAsCSV handles the empty
string itself before calling Read.
-/
import Go2Lean.Errors

open Std.WP

namespace Go2Lean.Csv

/-- [Go 1.24.11, readLine](https://github.com/golang/go/blob/go1.24.11/src/encoding/csv/reader.go#L251-L280)
normalizes CRLF even inside quotes and drops a single CR at EOF. -/
def normalize : List UInt8 → List UInt8
  | [] => []
  | [13] => []
  | 13 :: 10 :: bs => 10 :: normalize bs
  | b :: bs => b :: normalize bs

theorem normalize_length (bs : List UInt8) : (normalize bs).length ≤ bs.length := by
  induction bs using normalize.induct <;> rw [normalize] <;> simp_all <;> omega

/-- At the start of a field a quote opens a quoted field. After a
closing quote only another quote, a separator or the end is legal. -/
inductive Mode where
  | start | bare | quoted | closed
  deriving DecidableEq

inductive Action where
  | change (next : Mode)
  | add (next : Mode)
  | separate | finish | invalid

def step (m : Mode) (b : UInt8) : Action :=
  match m with
  | .quoted => if b = 34 then .change .closed else .add .quoted
  | _ =>
    if b = 44 then .separate
    else if b = 10 then .finish
    else if b = 34 then
      match m with
      | .start => .change .quoted
      | .closed => .add .quoted
      | _ => .invalid
    else if m = .closed then .invalid
    else .add .bare

structure Record where
  fields : List (List UInt8)
  valid : Bool

/-- [Go 1.24.11, readRecord](https://github.com/golang/go/blob/go1.24.11/src/encoding/csv/reader.go#L297-L451).
The field under construction and the completed fields accumulate in
reverse order. On a syntax error Go returns only the completed fields. -/
def scan : List UInt8 → Mode → List UInt8 → List (List UInt8) → Record
  | [], m, cur, acc =>
    if m = .quoted then ⟨acc.reverse, false⟩ else ⟨(cur.reverse :: acc).reverse, true⟩
  | b :: bs, m, cur, acc =>
    match step m b with
    | .change next => scan bs next cur acc
    | .add next => scan bs next (b :: cur) acc
    | .separate => scan bs .start [] (cur.reverse :: acc)
    | .finish => ⟨(cur.reverse :: acc).reverse, true⟩
    | .invalid => ⟨acc.reverse, false⟩

theorem scan_bounds (bs : List UInt8) (m : Mode) (cur : List UInt8) (acc : List (List UInt8))
    (n : Nat) (hc : cur.length + bs.length ≤ n) (ha : ∀ f ∈ acc, f.length ≤ n) :
    let r := scan bs m cur acc
    r.fields.length ≤ acc.length + bs.length + 1 ∧
      (r.valid = true → 0 < r.fields.length) ∧ (∀ f ∈ r.fields, f.length ≤ n) := by
  induction bs generalizing m cur acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hc
    rw [scan]
    split <;> simp <;> grind
  | cons b bs ih =>
    simp only [List.length_cons] at hc
    have hcur : cur.length ≤ n := by omega
    rw [scan]
    split
    · rename_i next _
      have h := ih next cur acc (by omega) ha
      exact ⟨by simp only [List.length_cons]; omega, h.2⟩
    · rename_i next _
      have h := ih next (b :: cur) acc (by simp only [List.length_cons]; omega) ha
      exact ⟨by simp only [List.length_cons]; omega, h.2⟩
    · have h := ih .start [] (cur.reverse :: acc) (by simp; omega) (by simp [hcur]; exact ha)
      refine ⟨?_, h.2⟩
      simp only [List.length_cons] at h ⊢
      omega
    · simp; grind
    · simp; exact ⟨by omega, ha⟩

/-- Skip empty physical lines only before starting the record. -/
def input (s : GoString) := (normalize s.data.toList).dropWhile (· == 10)

def first (s : GoString) := scan (input s) .start [] []

theorem first_bounds (s : GoString) :
    (first s).fields.length ≤ s.size + 1 ∧
      ((first s).valid = true → 0 < (first s).fields.length) ∧
      (∀ f ∈ (first s).fields, f.length ≤ s.size) := by
  have h : (input s).length ≤ s.size := by
    unfold input
    apply Nat.le_trans (List.dropWhile_sublist _).length_le
    simpa using normalize_length s.data.toList
  have hs := scan_bounds (input s) .start [] [] s.size (by simpa) (by simp)
  exact ⟨Nat.le_trans hs.1 (by simpa), hs.2⟩

def fields (s : GoString) : List GoString :=
  (first s).fields.attach.map fun f =>
    GoString.ofList f.val (Nat.lt_of_le_of_lt ((first_bounds s).2.2 _ f.property) s.size_lt)

@[simp] theorem fields_length (s : GoString) : (fields s).length = (first s).fields.length := by
  simp [fields]

/-- Only nil and io.EOF are observable. The error text is a placeholder. -/
def parseError := errorsNew (GoString.ofString "CSV parse error")

end Go2Lean.Csv

namespace Go2Lean.Std

/-- Go [encoding/csv.Reader.Read](https://github.com/golang/go/blob/go1.24.11/src/encoding/csv/reader.go#L195-L205)
for a fresh default reader. Status: exact fields and error category.
A string of n commas gives n+1 fields, which must fit a Go slice. -/
def csvRead (s : GoString) : GoM (Slice GoString × Option Err) :=
  if Csv.input s = [] then pure (default, Io.eof)
  else if h : (Csv.fields s).length < 2 ^ 63 then
    pure (Slice.ofList (Csv.fields s) h, if (Csv.first s).valid then none else Csv.parseError)
  else throw (.panic "too many CSV fields")

@[spec] theorem csvRead_spec (s : GoString) :
    ⦃ s.size + 1 < 2 ^ 63 ⦄ csvRead s
    ⦃ fun (xs, err) => xs.size ≤ s.size + 1 ∧ (err = none → 0 < xs.size) ∧
      (Err.isSentinel err "io.EOF" = true ↔ Csv.input s = []) ∧
      (Csv.input s ≠ [] → xs.data.toList = Csv.fields s ∧
        (err = none ↔ (Csv.first s).valid = true)) ⦄ := by
  have h := Csv.first_bounds s
  unfold csvRead
  split
  · vcgen
    simp_all [Io.eof, errorsSentinel, Err.isSentinel]
  · split
    · vcgen
      split <;> simp_all [Csv.parseError, errorsNew, Err.isSentinel, Slice.ofList]
    · vcgen
      simp_all
      omega

end Go2Lean.Std
