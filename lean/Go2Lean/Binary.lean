/-
Models of `encoding/binary`: the methods of `binary.BigEndian` and
`binary.LittleEndian` that read and write unsigned integers (issue #244).

`Binary.beValue` is the value of bytes with the most significant first, and
`Binary.beBytes n v` the `n` low bytes of `v` in that order. The little
endian forms are the same on the reversed bytes. Reads and writes check that all `n` bytes
are present first (`_ = b[n-1]`). A short buffer causes an index panic
before any write. The model records the panic category, omitting the
runtime's index and length. Put returns the updated slice, and Append
returns the extended slice. Both specify contents and length in the
slice value model. Capacity, allocation limits and backing store
identity are outside this model.
-/
import Go2Lean.Slice
import Go2Lean.Funcs

set_option linter.unusedVariables false

open Std.WP

namespace Go2Lean

namespace Binary

/-- The value of the bytes, the first byte most significant. -/
def beValue (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- The value of the bytes, the first byte least significant. -/
def leValue (l : List UInt8) : Nat := beValue l.reverse

/-- The `n` low bytes of `v`, the most significant first. -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, v => beBytes n (v / 256) ++ [UInt8.ofNat (v % 256)]

/-- The `n` low bytes of `v`, the least significant first. -/
def leBytes (n v : Nat) : List UInt8 := (beBytes n v).reverse

theorem foldl_value (acc : Nat) (l : List UInt8) :
    l.foldl (fun acc b => acc * 256 + b.toNat) acc = acc * 256 ^ l.length + beValue l := by
  induction l generalizing acc with
  | nil => simp [beValue]
  | cons b rest ih =>
    simp only [List.foldl_cons, beValue, List.length_cons] at *
    rw [ih, ih (0 * 256 + b.toNat)]
    simp only [Nat.pow_succ, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [Nat.mul_comm 256 (256 ^ rest.length)]

@[simp, go_simp] theorem beValue_nil : beValue [] = 0 := rfl

theorem beValue_append_single (l : List UInt8) (b : UInt8) :
    beValue (l ++ [b]) = beValue l * 256 + b.toNat := by
  simp [beValue, List.foldl_append]

theorem beValue_cons (b : UInt8) (l : List UInt8) :
    beValue (b :: l) = b.toNat * 256 ^ l.length + beValue l := by
  have := foldl_value (0 * 256 + b.toNat) l
  simp only [Nat.zero_mul, Nat.zero_add] at this
  simp only [beValue, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact this

theorem beValue_lt (l : List UInt8) : beValue l < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    rw [beValue_cons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have : b.toNat * 256 ^ rest.length + 256 ^ rest.length ≤ 256 ^ rest.length * 256 := by
      rw [Nat.mul_comm (256 ^ rest.length) 256, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hb
    omega

theorem leValue_lt (l : List UInt8) : leValue l < 256 ^ l.length := by
  have := beValue_lt l.reverse
  simpa [leValue] using this

@[simp, go_simp] theorem length_beBytes (n v : Nat) : (beBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [beBytes, ih]

@[simp, go_simp] theorem length_leBytes (n v : Nat) : (leBytes n v).length = n := by
  simp [leBytes]

/-- The bytes give back the value, modulo `256 ^ n`. -/
@[simp, go_simp] theorem beValue_beBytes (n v : Nat) : beValue (beBytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [beBytes, Nat.mod_one]
  | succ n ih =>
    rw [beBytes, beValue_append_single, ih]
    have h8 : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      simp
    rw [h8, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    omega

@[simp, go_simp] theorem leValue_leBytes (n v : Nat) : leValue (leBytes n v) = v % 256 ^ n := by
  simp [leValue, leBytes]

/-- The value of the first `n` bytes of a slice after a write of `n` bytes. -/
@[simp, go_simp] theorem beValue_take_beBytes (n v : Nat) (rest : List UInt8) :
    beValue ((beBytes n v ++ rest).take n) = v % 256 ^ n := by
  simp [List.take_append_of_le_length (by simp : n ≤ (beBytes n v).length),
    List.take_of_length_le (by simp : (beBytes n v).length ≤ n)]

@[simp, go_simp] theorem leValue_take_leBytes (n v : Nat) (rest : List UInt8) :
    leValue ((leBytes n v ++ rest).take n) = v % 256 ^ n := by
  simp [List.take_append_of_le_length (by simp : n ≤ (leBytes n v).length),
    List.take_of_length_le (by simp : (leBytes n v).length ≤ n)]

/-- The bytes of `v` in the order of `big`. -/
def bytesOf (big : Bool) (n v : Nat) : List UInt8 := if big then beBytes n v else leBytes n v

/-- The value of the bytes in the order of `big`. -/
def valueOf (big : Bool) (l : List UInt8) : Nat := if big then beValue l else leValue l

@[simp, go_simp] theorem length_bytesOf (big : Bool) (n v : Nat) : (bytesOf big n v).length = n := by
  cases big <;> simp [bytesOf]

theorem valueOf_lt (big : Bool) (l : List UInt8) : valueOf big l < 256 ^ l.length := by
  cases big
  · exact leValue_lt l
  · exact beValue_lt l

@[simp, go_simp] theorem valueOf_take_bytesOf (big : Bool) (n v : Nat) (rest : List UInt8) :
    valueOf big ((bytesOf big n v ++ rest).take n) = v % 256 ^ n := by
  cases big <;> simp [valueOf, bytesOf]

/-- Decoding followed by encoding recovers every byte, including leading zeros. -/
@[simp, go_simp] theorem bytesOf_valueOf (big : Bool) (l : List UInt8) :
    bytesOf big l.length (valueOf big l) = l := by
  have rev (xs : List UInt8) : beBytes xs.length (beValue xs.reverse) = xs.reverse := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.length_cons, List.reverse_cons, beValue_append_single, beBytes]
      have hb : b.toNat < 256 := b.toNat_lt
      rw [show (beValue bs.reverse * 256 + b.toNat) / 256 = beValue bs.reverse by omega,
          show (beValue bs.reverse * 256 + b.toNat) % 256 = b.toNat by omega, ih]
      simp
  cases big
  · simp [bytesOf, valueOf, leBytes, leValue, rev]
  · simpa [bytesOf, valueOf] using rev l.reverse

end Binary

namespace Std

open Binary

/-- `Uint16(b)` and the others: the value of the first `n` bytes. -/
def binaryUint (big : Bool) (n : Nat) (b : Slice UInt8) : GoM Nat :=
  if b.size < n then throw (.panic "index out of range")
  else pure (valueOf big (b.data.toList.take n))

/-- `PutUint16(b, v)` and the others: `b` with the bytes of `v` first. -/
def binaryPut (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat) : GoM (Slice UInt8) :=
  if h : b.size < n then throw (.panic "index out of range")
  else pure ⟨(bytesOf big n v ++ b.data.toList.drop n).toArray, by
    have := b.size_lt
    simp only [Slice.size] at h
    simp only [List.size_toArray, List.length_append, length_bytesOf, List.length_drop,
      Array.length_toList]
    omega⟩

/-- `AppendUint16(b, v)` and the others: `b`, then the bytes of `v`. -/
def binaryAppend (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat) (hn : n ≤ 8) : GoM (Slice UInt8) :=
  b.pushAll ⟨(bytesOf big n v).toArray, by simp; omega⟩

/-- Failure cases shared by both byte orders and all three widths. -/
theorem binaryUint_short (big : Bool) (n : Nat) (b : Slice UInt8) (h : b.size < n) :
    binaryUint big n b = throw (.panic "index out of range") := by
  rw [binaryUint, ite_eq_left h]

theorem binaryPut_short (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat) (h : b.size < n) :
    binaryPut big n b v = throw (.panic "index out of range") := by
  rw [binaryPut, dite_eq_left h]

theorem binaryAppend_overflow (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat)
    (hn : n ≤ 8) (h : 2 ^ 63 ≤ b.size + n) :
    binaryAppend big n b v hn = throw (.panic "out of memory") := by
  unfold binaryAppend Slice.pushAll
  split
  · rename_i hsize
    simp only [Slice.size, List.size_toArray, length_bytesOf] at hsize h
    omega
  · rfl

@[spec] theorem binaryUint_spec (big : Bool) (n : Nat) (b : Slice UInt8) :
    ⦃ n ≤ b.size ⦄ binaryUint big n b
    ⦃ fun r => r = valueOf big (b.data.toList.take n) ∧ r < 256 ^ n ⦄ := by
  have := valueOf_lt big (b.data.toList.take n)
  simp only [List.length_take, Array.length_toList] at this
  unfold binaryUint
  split
  · vcgen
    exfalso; omega
  · vcgen
    rw [Nat.min_eq_left ‹_›] at this
    exact this

theorem binaryPut_spec (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat) :
    ⦃ n ≤ b.size ⦄ binaryPut big n b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf big n v ++ b.data.toList.drop n ⦄ := by
  unfold binaryPut
  split
  · vcgen
    exfalso; omega
  · vcgen
    simp
    omega

theorem binaryAppend_spec (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat) (hn : n ≤ 8) :
    ⦃ b.size + n < 2 ^ 63 ⦄ binaryAppend big n b v hn
    ⦃ fun r => r.size = b.size + n ∧ r.data.toList = b.data.toList ++ bytesOf big n v ⦄ := by
  unfold binaryAppend Slice.pushAll
  split
  · vcgen <;> simp
  · vcgen
    exfalso
    simp at *
    omega

/-- A read of the same width and byte order recovers the value just written.
In particular, the original suffix cannot affect the read. -/
theorem binaryUint_after_put (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat)
    (hb : n ≤ b.size) (hv : v < 256 ^ n) :
    (binaryPut big n b v >>= binaryUint big n) = .ok v := by
  obtain ⟨r, hr, hs, hd⟩ := GoM.ok_of_triple (binaryPut_spec big n b v) hb
  obtain ⟨u, hu, he, _⟩ := GoM.ok_of_triple (binaryUint_spec big n r) (hs.symm ▸ hb)
  rw [hd, valueOf_take_bytesOf, Nat.mod_eq_of_lt hv] at he
  rw [hr, ← he]
  exact hu

/-- An append preserves every original byte and the new suffix decodes
to the input value. This holds even for a nonempty destination. -/
theorem binaryAppend_roundtrip (big : Bool) (n : Nat) (b : Slice UInt8) (v : Nat)
    (hn : n ≤ 8) (hv : v < 256 ^ n) :
    ⦃ b.size + n < 2 ^ 63 ⦄ binaryAppend big n b v hn
    ⦃ fun r => r.data.toList.take b.size = b.data.toList ∧
        valueOf big (r.data.toList.drop b.size) = v ⦄ := by
  apply triple_of
  intro h
  obtain ⟨r, hr, _, hd⟩ := GoM.ok_of_triple (binaryAppend_spec big n b v hn) h
  refine ⟨r, hr, ?_⟩
  have hl : b.size = b.data.toList.length := by simp
  rw [hd, hl, List.take_left, List.drop_left]
  cases big <;> simp [valueOf, bytesOf, Nat.mod_eq_of_lt hv]

/-- Go `binary.BigEndian.Uint16(b)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:155–158](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L155-L158) -/
def binaryBigUint16 (b : Slice UInt8) : GoM UInt16 := do
  let v ← binaryUint true 2 b
  pure (UInt16.ofNat v)

theorem binaryBigUint16_short (b : Slice UInt8) (h : b.size < 2) :
    binaryBigUint16 b = throw (.panic "index out of range") := by
  rw [binaryBigUint16, binaryUint_short true 2 b h]
  rfl

@[spec] theorem binaryBigUint16_spec (b : Slice UInt8) :
    ⦃ 2 ≤ b.size ⦄ binaryBigUint16 b
    ⦃ fun r => r.toNat = valueOf true (b.data.toList.take 2) ⦄ := by
  vcgen [binaryBigUint16]
  rename_i v h
  obtain ⟨rfl, hlt⟩ := h
  simp
  omega

/-- Go `binary.BigEndian.PutUint16(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:161–165](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L161-L165) -/
def binaryBigPutUint16 (b : Slice UInt8) (v : UInt16) : GoM (Slice UInt8) := binaryPut true 2 b v.toNat

@[spec] theorem binaryBigPutUint16_spec (b : Slice UInt8) (v : UInt16) :
    ⦃ 2 ≤ b.size ⦄ binaryBigPutUint16 b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf true 2 v.toNat ++ b.data.toList.drop 2 ⦄ :=
  binaryPut_spec true 2 b v.toNat

/-- Go `binary.BigEndian.AppendUint16(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:168–173](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L168-L173) -/
def binaryBigAppendUint16 (b : Slice UInt8) (v : UInt16) : GoM (Slice UInt8) :=
  binaryAppend true 2 b v.toNat (by decide)

@[spec] theorem binaryBigAppendUint16_spec (b : Slice UInt8) (v : UInt16) :
    ⦃ b.size + 2 < 2 ^ 63 ⦄ binaryBigAppendUint16 b v
    ⦃ fun r => r.size = b.size + 2 ∧ r.data.toList = b.data.toList ++ bytesOf true 2 v.toNat ⦄ :=
  binaryAppend_spec true 2 b v.toNat (by decide)

/-- Go `binary.BigEndian.Uint32(b)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:176–179](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L176-L179) -/
def binaryBigUint32 (b : Slice UInt8) : GoM UInt32 := do
  let v ← binaryUint true 4 b
  pure (UInt32.ofNat v)

theorem binaryBigUint32_short (b : Slice UInt8) (h : b.size < 4) :
    binaryBigUint32 b = throw (.panic "index out of range") := by
  rw [binaryBigUint32, binaryUint_short true 4 b h]
  rfl

@[spec] theorem binaryBigUint32_spec (b : Slice UInt8) :
    ⦃ 4 ≤ b.size ⦄ binaryBigUint32 b
    ⦃ fun r => r.toNat = valueOf true (b.data.toList.take 4) ⦄ := by
  vcgen [binaryBigUint32]
  rename_i v h
  obtain ⟨rfl, hlt⟩ := h
  simp
  omega

/-- Go `binary.BigEndian.PutUint32(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:182–188](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L182-L188) -/
def binaryBigPutUint32 (b : Slice UInt8) (v : UInt32) : GoM (Slice UInt8) := binaryPut true 4 b v.toNat

@[spec] theorem binaryBigPutUint32_spec (b : Slice UInt8) (v : UInt32) :
    ⦃ 4 ≤ b.size ⦄ binaryBigPutUint32 b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf true 4 v.toNat ++ b.data.toList.drop 4 ⦄ :=
  binaryPut_spec true 4 b v.toNat

/-- Go `binary.BigEndian.AppendUint32(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:191–198](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L191-L198) -/
def binaryBigAppendUint32 (b : Slice UInt8) (v : UInt32) : GoM (Slice UInt8) :=
  binaryAppend true 4 b v.toNat (by decide)

@[spec] theorem binaryBigAppendUint32_spec (b : Slice UInt8) (v : UInt32) :
    ⦃ b.size + 4 < 2 ^ 63 ⦄ binaryBigAppendUint32 b v
    ⦃ fun r => r.size = b.size + 4 ∧ r.data.toList = b.data.toList ++ bytesOf true 4 v.toNat ⦄ :=
  binaryAppend_spec true 4 b v.toNat (by decide)

/-- Go `binary.BigEndian.Uint64(b)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:201–205](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L201-L205) -/
def binaryBigUint64 (b : Slice UInt8) : GoM UInt64 := do
  let v ← binaryUint true 8 b
  pure (UInt64.ofNat v)

theorem binaryBigUint64_short (b : Slice UInt8) (h : b.size < 8) :
    binaryBigUint64 b = throw (.panic "index out of range") := by
  rw [binaryBigUint64, binaryUint_short true 8 b h]
  rfl

@[spec] theorem binaryBigUint64_spec (b : Slice UInt8) :
    ⦃ 8 ≤ b.size ⦄ binaryBigUint64 b
    ⦃ fun r => r.toNat = valueOf true (b.data.toList.take 8) ⦄ := by
  vcgen [binaryBigUint64]
  rename_i v h
  obtain ⟨rfl, hlt⟩ := h
  simp
  omega

/-- Go `binary.BigEndian.PutUint64(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:208–218](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L208-L218) -/
def binaryBigPutUint64 (b : Slice UInt8) (v : UInt64) : GoM (Slice UInt8) := binaryPut true 8 b v.toNat

@[spec] theorem binaryBigPutUint64_spec (b : Slice UInt8) (v : UInt64) :
    ⦃ 8 ≤ b.size ⦄ binaryBigPutUint64 b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf true 8 v.toNat ++ b.data.toList.drop 8 ⦄ :=
  binaryPut_spec true 8 b v.toNat

/-- Go `binary.BigEndian.AppendUint64(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:221–232](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L221-L232) -/
def binaryBigAppendUint64 (b : Slice UInt8) (v : UInt64) : GoM (Slice UInt8) :=
  binaryAppend true 8 b v.toNat (by decide)

@[spec] theorem binaryBigAppendUint64_spec (b : Slice UInt8) (v : UInt64) :
    ⦃ b.size + 8 < 2 ^ 63 ⦄ binaryBigAppendUint64 b v
    ⦃ fun r => r.size = b.size + 8 ∧ r.data.toList = b.data.toList ++ bytesOf true 8 v.toNat ⦄ :=
  binaryAppend_spec true 8 b v.toNat (by decide)

/-- Go `binary.LittleEndian.Uint16(b)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:69–72](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L69-L72) -/
def binaryLittleUint16 (b : Slice UInt8) : GoM UInt16 := do
  let v ← binaryUint false 2 b
  pure (UInt16.ofNat v)

theorem binaryLittleUint16_short (b : Slice UInt8) (h : b.size < 2) :
    binaryLittleUint16 b = throw (.panic "index out of range") := by
  rw [binaryLittleUint16, binaryUint_short false 2 b h]
  rfl

@[spec] theorem binaryLittleUint16_spec (b : Slice UInt8) :
    ⦃ 2 ≤ b.size ⦄ binaryLittleUint16 b
    ⦃ fun r => r.toNat = valueOf false (b.data.toList.take 2) ⦄ := by
  vcgen [binaryLittleUint16]
  rename_i v h
  obtain ⟨rfl, hlt⟩ := h
  simp
  omega

/-- Go `binary.LittleEndian.PutUint16(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:75–79](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L75-L79) -/
def binaryLittlePutUint16 (b : Slice UInt8) (v : UInt16) : GoM (Slice UInt8) := binaryPut false 2 b v.toNat

@[spec] theorem binaryLittlePutUint16_spec (b : Slice UInt8) (v : UInt16) :
    ⦃ 2 ≤ b.size ⦄ binaryLittlePutUint16 b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf false 2 v.toNat ++ b.data.toList.drop 2 ⦄ :=
  binaryPut_spec false 2 b v.toNat

/-- Go `binary.LittleEndian.AppendUint16(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:82–87](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L82-L87) -/
def binaryLittleAppendUint16 (b : Slice UInt8) (v : UInt16) : GoM (Slice UInt8) :=
  binaryAppend false 2 b v.toNat (by decide)

@[spec] theorem binaryLittleAppendUint16_spec (b : Slice UInt8) (v : UInt16) :
    ⦃ b.size + 2 < 2 ^ 63 ⦄ binaryLittleAppendUint16 b v
    ⦃ fun r => r.size = b.size + 2 ∧ r.data.toList = b.data.toList ++ bytesOf false 2 v.toNat ⦄ :=
  binaryAppend_spec false 2 b v.toNat (by decide)

/-- Go `binary.LittleEndian.Uint32(b)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:90–93](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L90-L93) -/
def binaryLittleUint32 (b : Slice UInt8) : GoM UInt32 := do
  let v ← binaryUint false 4 b
  pure (UInt32.ofNat v)

theorem binaryLittleUint32_short (b : Slice UInt8) (h : b.size < 4) :
    binaryLittleUint32 b = throw (.panic "index out of range") := by
  rw [binaryLittleUint32, binaryUint_short false 4 b h]
  rfl

@[spec] theorem binaryLittleUint32_spec (b : Slice UInt8) :
    ⦃ 4 ≤ b.size ⦄ binaryLittleUint32 b
    ⦃ fun r => r.toNat = valueOf false (b.data.toList.take 4) ⦄ := by
  vcgen [binaryLittleUint32]
  rename_i v h
  obtain ⟨rfl, hlt⟩ := h
  simp
  omega

/-- Go `binary.LittleEndian.PutUint32(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:96–102](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L96-L102) -/
def binaryLittlePutUint32 (b : Slice UInt8) (v : UInt32) : GoM (Slice UInt8) := binaryPut false 4 b v.toNat

@[spec] theorem binaryLittlePutUint32_spec (b : Slice UInt8) (v : UInt32) :
    ⦃ 4 ≤ b.size ⦄ binaryLittlePutUint32 b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf false 4 v.toNat ++ b.data.toList.drop 4 ⦄ :=
  binaryPut_spec false 4 b v.toNat

/-- Go `binary.LittleEndian.AppendUint32(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:105–112](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L105-L112) -/
def binaryLittleAppendUint32 (b : Slice UInt8) (v : UInt32) : GoM (Slice UInt8) :=
  binaryAppend false 4 b v.toNat (by decide)

@[spec] theorem binaryLittleAppendUint32_spec (b : Slice UInt8) (v : UInt32) :
    ⦃ b.size + 4 < 2 ^ 63 ⦄ binaryLittleAppendUint32 b v
    ⦃ fun r => r.size = b.size + 4 ∧ r.data.toList = b.data.toList ++ bytesOf false 4 v.toNat ⦄ :=
  binaryAppend_spec false 4 b v.toNat (by decide)

/-- Go `binary.LittleEndian.Uint64(b)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:115–119](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L115-L119) -/
def binaryLittleUint64 (b : Slice UInt8) : GoM UInt64 := do
  let v ← binaryUint false 8 b
  pure (UInt64.ofNat v)

theorem binaryLittleUint64_short (b : Slice UInt8) (h : b.size < 8) :
    binaryLittleUint64 b = throw (.panic "index out of range") := by
  rw [binaryLittleUint64, binaryUint_short false 8 b h]
  rfl

@[spec] theorem binaryLittleUint64_spec (b : Slice UInt8) :
    ⦃ 8 ≤ b.size ⦄ binaryLittleUint64 b
    ⦃ fun r => r.toNat = valueOf false (b.data.toList.take 8) ⦄ := by
  vcgen [binaryLittleUint64]
  rename_i v h
  obtain ⟨rfl, hlt⟩ := h
  simp
  omega

/-- Go `binary.LittleEndian.PutUint64(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:122–132](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L122-L132) -/
def binaryLittlePutUint64 (b : Slice UInt8) (v : UInt64) : GoM (Slice UInt8) := binaryPut false 8 b v.toNat

@[spec] theorem binaryLittlePutUint64_spec (b : Slice UInt8) (v : UInt64) :
    ⦃ 8 ≤ b.size ⦄ binaryLittlePutUint64 b v
    ⦃ fun r => r.size = b.size ∧ r.data.toList = bytesOf false 8 v.toNat ++ b.data.toList.drop 8 ⦄ :=
  binaryPut_spec false 8 b v.toNat

/-- Go `binary.LittleEndian.AppendUint64(b, v)`. Status: exact.
[Go 1.24.11, src/encoding/binary/binary.go:135–146](https://github.com/golang/go/blob/go1.24.11/src/encoding/binary/binary.go#L135-L146) -/
def binaryLittleAppendUint64 (b : Slice UInt8) (v : UInt64) : GoM (Slice UInt8) :=
  binaryAppend false 8 b v.toNat (by decide)

@[spec] theorem binaryLittleAppendUint64_spec (b : Slice UInt8) (v : UInt64) :
    ⦃ b.size + 8 < 2 ^ 63 ⦄ binaryLittleAppendUint64 b v
    ⦃ fun r => r.size = b.size + 8 ∧ r.data.toList = b.data.toList ++ bytesOf false 8 v.toNat ⦄ :=
  binaryAppend_spec false 8 b v.toNat (by decide)

end Std

end Go2Lean
