/-
Go 1.24.11 net.ParseIP and the IPv4 and IPv6 syntax it takes from
[net/netip](https://github.com/golang/go/blob/go1.24.11/src/net/netip/netip.go#L115-L342).
ParseIP rejects both an empty zone and a nonempty zone, so '%' can
be rejected as an invalid digit in either kind of field.
-/
import Go2Lean.Hex

open Std.WP

namespace Go2Lean
namespace NetIP

private abbrev Bytes := List UInt8

/-- A decimal octet, with no leading zero except for zero itself. -/
private def octet (s : Bytes) : Option UInt8 := do
  guard (1 ≤ s.length ∧ s.length ≤ 3)
  guard (s.length = 1 ∨ s.head? ≠ some 48)
  let mut n := 0
  for c in s do
    guard (48 ≤ c ∧ c ≤ 57)
    n := 10 * n + (c.toNat - 48)
  guard (n ≤ 255)
  return n.toUInt8

private def ipv4 (s : Bytes) : Option Bytes := do
  let [a, b, c, d] := s.splitOn 46 | none
  return [← octet a, ← octet b, ← octet c, ← octet d]

/-- One IPv6 field, in network byte order. -/
private def group (s : Bytes) : Option Bytes := do
  guard (1 ≤ s.length ∧ s.length ≤ 4)
  let mut n := 0
  for c in s do
    n := 16 * n + (← Hex.value c).toNat
  return [(n / 256).toUInt8, n.toUInt8]

/-- Locate the first '::'. A second one will leave an empty field
that fails the digit check. -/
private def ellipsis : Bytes → Option (Bytes × Bytes)
  | 58 :: 58 :: rest => some ([], rest)
  | c :: rest => (ellipsis rest).map fun (l, r) => (c :: l, r)
  | [] => none

/-- Only the very last field may use dotted decimal, counting as two
16-bit fields. An empty side of '::' contributes no fields. -/
private def fields (s : Bytes) (allowIPv4 : Bool) : Option Bytes := do
  if s.isEmpty then return []
  let mut out := []
  let parts := s.splitOn 58
  for field in parts, i in [:parts.length] do
    if allowIPv4 && i + 1 == parts.length && field.contains 46 then
      out := out ++ (← ipv4 field)
    else
      out := out ++ (← group field)
  return out

private def address (s : GoString) : Option Bytes := do
  -- The longest form uses six four-digit fields and a dotted IPv4 tail.
  guard (s.size ≤ 6 * 5 + 15)
  let b := s.data.toList
  if !b.contains 58 then
    return List.replicate 10 0 ++ [255, 255] ++ (← ipv4 b)
  match ellipsis b with
  | none => fields b true
  | some (l, r) =>
    let left ← fields l false
    let right ← fields r true
    let n := left.length + right.length
    guard (n < 16)
    return left ++ List.replicate (16 - n) 0 ++ right

/-- A valid address occupies exactly 16 bytes. This also checks the
number of fields in an uncompressed IPv6 address. -/
def parse (s : GoString) : Option (List UInt8) :=
  (address s).filter fun b => b.length == 16

theorem parse_length (s : GoString) (b : List UInt8) (h : parse s = some b) :
    b.length = 16 := by
  simpa using (Option.filter_eq_some_iff.mp h).2

end NetIP

namespace Std

/-- Go [net.ParseIP](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L521-L540).
Status: exact for the bytes and length. Invalid input yields the empty
slice (Go nil). IPv4 uses the IPv4-mapped IPv6 representation. -/
def netParseIP (s : GoString) : GoM (Slice UInt8) :=
  match h : NetIP.parse s with
  | none => pure default
  | some b => pure (Slice.ofList b (by rw [NetIP.parse_length s b h]; decide))

@[spec] theorem netParseIP_spec (s : GoString) :
    ⦃ True ⦄ netParseIP s
    ⦃ fun ip => ip.data.toList = (NetIP.parse s).getD [] ∧
      ip.size = (if (NetIP.parse s).isSome then 16 else 0) ⦄ := by
  unfold netParseIP
  split
  · rename_i h
    exact triple_pure (by rw [h]; exact ⟨rfl, rfl⟩)
  · rename_i b h
    exact triple_pure (by simp [h, Slice.size, Slice.ofList, NetIP.parse_length s b h])

end Std
end Go2Lean
