/-
An owned hash.Hash from crypto/md5.New or crypto/sha1.New (#554).

Domain: the standard Go 1.24.11 implementations in normal mode. Exclude
FIPS 140-only mode (Write can return an error and Sum can panic), the
BoringCrypto backend, custom or nil interfaces, and restored or externally
modified state. A receiver has one owner and is threaded through Reset
and Write. No other name may observe mutations of the receiver or writes
through spare capacity of the Sum argument. As with Slice, ordinary
allocation failures are outside the model.
[Go 1.24.11, src/hash/hash.go:26–46](https://github.com/golang/go/blob/go1.24.11/src/hash/hash.go#L26-L46)
[Go 1.24.11, src/crypto/internal/fips140only/fips140only.go:17–19](https://github.com/golang/go/blob/go1.24.11/src/crypto/internal/fips140only/fips140only.go#L17-L19)

This models the interface only. The message is a logical history of the
bytes written since Reset. It need not fit into one Go slice. A digest is
an opaque function of the algorithm and this history, with a fixed length.
The compiled placeholder conveys no information about the digest bytes.
-/
import Go2Lean.Slices

open Std.WP

namespace Go2Lean

inductive HashAlgorithm where
  | md5
  | sha1
  deriving Repr

structure HashState where
  algorithm : HashAlgorithm
  message : List UInt8 := []

namespace HashState

/-- The sizes of the standard digest results in bytes.
[Go 1.24.11, src/crypto/md5/md5.go:25–29](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L25-L29)
[Go 1.24.11, src/crypto/sha1/sha1.go:24–28](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L24-L28) -/
def digestSize (h : HashState) : Nat :=
  match h.algorithm with
  | .md5 => 16
  | .sha1 => 20

@[simp, go_simp] theorem digestSize_md5 (msg : List UInt8) :
    digestSize ⟨.md5, msg⟩ = 16 := rfl

@[simp, go_simp] theorem digestSize_sha1 (msg : List UInt8) :
    digestSize ⟨.sha1, msg⟩ = 20 := rfl

theorem digestSize_cases (h : HashState) : h.digestSize = 16 ∨ h.digestSize = 20 := by
  cases h with
  | mk alg msg => cases alg <;> simp

/-- Status: havoc for the bytes. No property of the digest contents is
assumed. An unchanged hash always supplies the same suffix. -/
opaque digest (h : HashState) : Vector UInt8 h.digestSize :=
  placeholder "hashDigest" fun _ => Vector.replicate h.digestSize 0

@[simp, go_simp] theorem digest_length (h : HashState) :
    h.digest.toList.length = h.digestSize := Vector.length_toList

end HashState

namespace Std

/-- Go md5.New(). Status: exact initial state under the module assumptions.
[Go 1.24.11, src/crypto/md5/md5.go:106–110](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L106-L110) -/
def md5New : GoM HashState := pure { algorithm := .md5 }

@[spec] theorem md5New_spec :
    ⦃ True ⦄ md5New ⦃ fun h => h = ⟨.md5, []⟩ ⦄ := triple_pure rfl

/-- Go sha1.New(). Status: exact initial state under the module assumptions.
[Go 1.24.11, src/crypto/sha1/sha1.go:110–117](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L110-L117) -/
def sha1New : GoM HashState := pure { algorithm := .sha1 }

@[spec] theorem sha1New_spec :
    ⦃ True ⦄ sha1New ⦃ fun h => h = ⟨.sha1, []⟩ ⦄ := triple_pure rfl

/-- Go h.Reset(). Status: exact under the module assumptions.
[Go 1.24.11, src/crypto/md5/md5.go:46–53](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L46-L53)
[Go 1.24.11, src/crypto/sha1/sha1.go:96–104](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L96-L104) -/
def hashReset (h : HashState) : GoM HashState := pure { algorithm := h.algorithm }

@[spec] theorem hashReset_spec (h : HashState) :
    ⦃ True ⦄ hashReset h
    ⦃ fun r => r = ⟨h.algorithm, []⟩ ∧ r.digestSize = h.digestSize ⦄ :=
  triple_pure ⟨rfl, rfl⟩

/-- Go h.Write(p). Status: exact count, error and history under the
module assumptions. The last component is the updated receiver.
[Go 1.24.11, src/crypto/md5/md5.go:116–151](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L116-L151)
[Go 1.24.11, src/crypto/sha1/sha1.go:123–148](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L123-L148) -/
def hashWrite (h : HashState) (p : Slice UInt8) : GoM (Int64 × Option Err × HashState) :=
  pure (p.len, none, { h with message := h.message ++ p.data.toList })

@[spec] theorem hashWrite_spec (h : HashState) (p : Slice UInt8) :
    ⦃ True ⦄ hashWrite h p
    ⦃ fun (n, e, r) => n = p.len ∧ n.toInt = p.size ∧ e = none ∧
        r = ⟨h.algorithm, h.message ++ p.data.toList⟩ ∧ r.digestSize = h.digestSize ⦄ :=
  triple_pure ⟨rfl, Slice.toInt_len p, rfl, rfl, rfl⟩

/-- Go h.Size(). Status: exact.
[Go 1.24.11, src/crypto/md5/md5.go:112](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L112)
[Go 1.24.11, src/crypto/sha1/sha1.go:119](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L119) -/
def hashSize (h : HashState) : GoM Int64 := pure (Int64.ofNat h.digestSize)

@[spec] theorem hashSize_spec (h : HashState) :
    ⦃ True ⦄ hashSize h
    ⦃ fun n => n.toInt = (h.digestSize : Int) ∧ (n.toInt = 16 ∨ n.toInt = 20) ⦄ := by
  unfold hashSize
  apply triple_pure
  cases h with
  | mk alg msg => cases alg <;> simp

/-- Go h.BlockSize(). Status: exact.
[Go 1.24.11, src/crypto/md5/md5.go:114](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L114)
[Go 1.24.11, src/crypto/sha1/sha1.go:121](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L121) -/
def hashBlockSize (_h : HashState) : GoM Int64 := pure 64

@[spec] theorem hashBlockSize_spec (h : HashState) :
    ⦃ True ⦄ hashBlockSize h ⦃ fun n => n = 64 ⦄ := triple_pure rfl

/-- Go h.Sum(dst). Status: exact prefix and length, havoc for the digest
bytes. Sum uses a copy of h and leaves the receiver unchanged.
[Go 1.24.11, src/crypto/md5/md5.go:153–163](https://github.com/golang/go/blob/go1.24.11/src/crypto/md5/md5.go#L153-L163)
[Go 1.24.11, src/crypto/sha1/sha1.go:150–161](https://github.com/golang/go/blob/go1.24.11/src/crypto/sha1/sha1.go#L150-L161)
[Go 1.24.11, src/runtime/slice.go:177–192](https://github.com/golang/go/blob/go1.24.11/src/runtime/slice.go#L177-L192) -/
def hashSum (h : HashState) (dst : Slice UInt8) : GoM (Slice UInt8) :=
  if hs : dst.size + h.digestSize < 2^63 then
    pure (Slice.ofList (dst.data.toList ++ h.digest.toList) (by simpa using hs))
  else throw (.panic "growslice: len out of range")

theorem hashSum_overflow (h : HashState) (dst : Slice UInt8)
    (hs : 2^63 ≤ dst.size + h.digestSize) :
    hashSum h dst = throw (.panic "growslice: len out of range") := by
  rw [hashSum, dite_eq_right (Nat.not_lt.mpr hs)]

@[spec] theorem hashSum_spec (h : HashState) (dst : Slice UInt8) :
    ⦃ dst.size + h.digestSize < 2^63 ∨ dst.size + 20 < 2^63 ⦄ hashSum h dst
    ⦃ fun r => r.size = dst.size + h.digestSize ∧
        (r.size = dst.size + 16 ∨ r.size = dst.size + 20) ∧
        r.data.toList = dst.data.toList ++ h.digest.toList ∧
        r.data.toList.take dst.size = dst.data.toList ∧
        r.data.toList.drop dst.size = h.digest.toList ⦄ := by
  apply triple_of
  intro bound
  have hs : dst.size + h.digestSize < 2^63 := by have := h.digestSize_cases; omega
  rw [hashSum, dite_eq_left hs]
  refine ⟨_, rfl, ?_⟩
  simp only [Slice.ofList, Slice.size, List.size_toArray, List.length_append,
    Array.length_toList, HashState.digest_length, List.toList_toArray]
  exact ⟨trivial, by have := h.digestSize_cases; omega, trivial,
    List.take_left' (by simp), List.drop_left' (by simp)⟩

end Std

end Go2Lean
