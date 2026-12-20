/-
Go 1.24.11 net.IP and net.IPMask text for pflag (#604).
A nonempty To4 result aliases the input. Callers must keep this alias
read-only or transfer ownership to the result.
-/
import Go2Lean.Hex

open Std.WP

namespace Go2Lean
namespace NetIP

/-- IPv4 addresses are either four bytes or 16 bytes with the IPv4-mapped prefix.
[Go 1.24.11, net/ip.go:213–224](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L213-L224) -/
def to4 (ip : List UInt8) : Option (List UInt8) :=
  if ip.length = 4 then some ip
  else if ip.length = 16 ∧ ip.take 12 = List.replicate 10 0 ++ [255, 255] then some (ip.drop 12)
  else none

theorem to4_length (ip out : List UInt8) (h : to4 ip = some out) : out.length = 4 := by
  unfold to4 at h
  split at h
  · simpa [← Option.some.inj h] using ‹ip.length = 4›
  · split at h
    · rename_i hm
      simp [← Option.some.inj h, hm.1]
    · contradiction

private def decimal (x : UInt8) : List UInt8 :=
  let units := 48 + x % 10
  let tens := 48 + x / 10 % 10
  if x < 10 then [units]
  else if x < 100 then [tens, units]
  else [48 + x / 100, tens, units]

private def hexWord (n : Nat) : List UInt8 :=
  let digit := fun k : Nat => Hex.digit ((n / k) % 16).toUInt8
  if n < 16 then [digit 1]
  else if n < 256 then [digit 16, digit 1]
  else if n < 4096 then [digit 256, digit 16, digit 1]
  else [digit 4096, digit 256, digit 16, digit 1]

private def join {α : Type} (f : α → List UInt8) (sep : UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => f x ++ (if xs.isEmpty then [] else sep :: join f sep xs)

private theorem join_length {α : Type} (f : α → List UInt8) (sep : UInt8)
    (limit : Nat) (hf : ∀ x, (f x).length ≤ limit) (xs : List α) :
    (join f sep xs).length ≤ limit * xs.length + xs.length - 1 := by
  induction xs with
  | nil => simp [join]
  | cons x xs ih =>
    rw [join, List.length_append, List.length_cons, Nat.mul_succ]
    have := hf x
    split
    · simp only [List.length_nil]; omega
    · rename_i h
      have hpos : 0 < xs.length := by cases xs <;> simp_all
      simp only [List.length_cons]
      omega

/-- Go compresses the first longest run of at least two zero words.
[Go 1.24.11, net/netip/netip.go:910–940](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L910-L940) -/
private def renderIPv6 (ip : List UInt8) : List UInt8 :=
  let words := (List.range 8).map fun i => 256 * ip[2 * i]!.toNat + ip[2 * i + 1]!.toNat
  let best := (List.range 8).foldl (fun (best : Nat × Nat) i =>
    let len := ((words.drop i).takeWhile (· == 0)).length
    if len > best.2 then (i, len) else best) (0, 0)
  if 2 ≤ best.2 ∧ best.1 + best.2 ≤ words.length then
    join hexWord 58 (words.take best.1) ++ [58, 58] ++ join hexWord 58 (words.drop (best.1 + best.2))
  else join hexWord 58 words

private theorem renderIPv6_length (ip : List UInt8) : (renderIPv6 ip).length ≤ 39 := by
  have hj := join_length hexWord 58 4 (by
    intro n
    unfold hexWord
    dsimp
    repeat' split
    all_goals simp)
  unfold renderIPv6
  dsimp only
  generalize hw : (List.range 8).map _ = words
  have hl : words.length = 8 := by simp [← hw]
  generalize List.foldl _ _ _ = best
  split
  · have h₁ := hj (words.take best.1)
    have h₂ := hj (words.drop (best.1 + best.2))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop] at *
    omega
  · have := hj words
    omega

/-- Go uses dotted decimal for both IPv4 forms. A nonempty malformed address
is a question mark followed by lowercase hex. -/
def text (ip : List UInt8) : List UInt8 :=
  if ip.isEmpty then [60, 110, 105, 108, 62]
  else match to4 ip with
    | some v4 => join decimal 46 v4
    | none => if ip.length = 16 then renderIPv6 ip else 63 :: Hex.encodeList ip

def maskText (m : List UInt8) : List UInt8 :=
  if m.isEmpty then [60, 110, 105, 108, 62] else Hex.encodeList m

theorem text_length_le (ip : List UInt8) (h : ip.length = 4 ∨ ip.length = 16) :
    (text ip).length ≤ 39 := by
  unfold text
  split
  · decide
  · split
    · rename_i v4 he
      have := join_length decimal 46 3 (by
        intro x
        unfold decimal
        dsimp
        repeat' split
        all_goals simp) v4
      rw [to4_length ip v4 he] at this
      omega
    · split
      · exact renderIPv6_length ip
      · simp only [List.length_cons, Hex.length_encodeList]
        omega

theorem maskText_length_le (m : List UInt8) (h : m.length = 4 ∨ m.length = 16) :
    (maskText m).length ≤ 32 := by
  unfold maskText
  split
  · decide
  · rw [Hex.length_encodeList]
    omega

end NetIP

namespace Std

/-- Go `ip.To4()`.
Status: exact bytes, with nil represented by the empty slice. Go returns the
original slice or a view of its last four bytes. A caller must not observe
mutations through a second name.
[Go 1.24.11, net/ip.go:213–224](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L213-L224) -/
def netIPTo4 (ip : Slice UInt8) : GoM (Slice UInt8) :=
  match h : NetIP.to4 ip.data.toList with
  | none => pure default
  | some v4 => pure (Slice.ofList v4 (by rw [NetIP.to4_length _ _ h]; decide))

@[spec] theorem netIPTo4_spec (ip : Slice UInt8) :
    ⦃ True ⦄ netIPTo4 ip
    ⦃ fun r => r.data.toList = (NetIP.to4 ip.data.toList).getD [] ∧
      (r.size = 0 ↔ NetIP.to4 ip.data.toList = none) ∧ (r.size = 0 ∨ r.size = 4) ⦄ := by
  unfold netIPTo4
  split
  · rename_i h
    refine triple_pure ?_
    rw [h]
    exact ⟨rfl, iff_of_true rfl rfl, Or.inl rfl⟩
  · rename_i v4 h
    refine triple_pure ?_
    simp [Slice.ofList, Slice.size, h, NetIP.to4_length _ _ h]

/-- Go `net.IPv4Mask(a, b, c, d)`.
Status: exact four bytes in a fresh slice.
[Go 1.24.11, net/ip.go:67–74](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L67-L74) -/
def netIPv4Mask (a b c d : UInt8) : GoM (Slice UInt8) :=
  pure (Slice.ofList [a, b, c, d])

@[spec] theorem netIPv4Mask_spec (a b c d : UInt8) :
    ⦃ True ⦄ netIPv4Mask a b c d
    ⦃ fun r => r.size = 4 ∧ r.data.toList = [a, b, c, d] ⦄ := by
  exact triple_pure ⟨rfl, rfl⟩

/-- Go `ip.String()`.
Status: exact for strings representable in a signed 64-bit Go int.
[Go 1.24.11, net/ip.go:296–344](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L296-L344) -/
def netIPString (ip : Slice UInt8) : GoM GoString :=
  let bs := NetIP.text ip.data.toList
  if h : bs.length < 2 ^ 63 then pure (GoString.ofList bs h)
  else throw (.panic "out of memory")

@[spec] theorem netIPString_spec (ip : Slice UInt8) :
    ⦃ 2 * ip.size + 1 < 2 ^ 63 ⦄ netIPString ip
    ⦃ fun r => r.data.toList = NetIP.text ip.data.toList ∧
      (ip.size = 4 ∨ ip.size = 16 → r.size ≤ 39) ⦄ := by
  have bound (h : ip.size = 4 ∨ ip.size = 16) :=
    NetIP.text_length_le ip.data.toList (by simpa [Slice.size] using h)
  unfold netIPString
  dsimp only
  split
  · vcgen <;> simp [GoString.ofList]
    exact bound (by assumption)
  · vcgen
    rename_i hn h
    exfalso
    apply hn
    by_cases valid : ip.data.size = 4 ∨ ip.data.size = 16
    · have := bound valid
      omega
    · simp [NetIP.text, NetIP.to4, (not_or.mp valid).1, (not_or.mp valid).2]
      split <;> simp_all

/-- Go `mask.String()`.
Status: exact for strings representable in a signed 64-bit Go int.
[Go 1.24.11, net/ip.go:449–454](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L449-L454) -/
def netIPMaskString (m : Slice UInt8) : GoM GoString :=
  let bs := NetIP.maskText m.data.toList
  if h : bs.length < 2 ^ 63 then pure (GoString.ofList bs h)
  else throw (.panic "out of memory")

@[spec] theorem netIPMaskString_spec (m : Slice UInt8) :
    ⦃ 2 * m.size < 2 ^ 63 ⦄ netIPMaskString m
    ⦃ fun r => r.data.toList = NetIP.maskText m.data.toList ∧
      (m.size ≠ 0 → r.size = 2 * m.size) ⦄ := by
  unfold netIPMaskString
  dsimp only
  split
  · vcgen <;> simp_all [GoString.ofList, NetIP.maskText]
  · vcgen
    rename_i hn h
    exfalso
    apply hn
    unfold NetIP.maskText
    split
    · decide
    · simpa [Slice.size] using h

end Std
end Go2Lean
