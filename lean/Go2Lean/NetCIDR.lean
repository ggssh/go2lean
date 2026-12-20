/-
Network prefixes used by spf13/pflag (#604). Go 1.24.11 net/ip.go.
The model observes bytes, not backing arrays or pointer identity. As in
the other slice models, nil and empty byte slices have the same value.
-/
import Go2Lean.NetIP
import Go2Lean.NetIPText
import Go2Lean.Strings

open Std.WP

namespace Go2Lean

/-- Go net.IPNet. The pointer receiver of String is an Option IPNet. -/
structure IPNet where
  IP : Slice UInt8 := default
  Mask : Slice UInt8 := default
  deriving Inhabited, Repr

namespace NetCIDR

/-- Go [CIDRMask](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L79-L98)
for a validated prefix and a width in bytes. Each octet has its high
bits set, up to the number of ones remaining at its start. -/
def mask (ones width : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (256 - 2 ^ (8 - (ones - 8 * i)))

@[simp] theorem mask_length (ones width : Nat) : (mask ones width).length = width := by
  simp [mask]

/-- Only the original address syntax determines the prefix width. For
example, ::ffff:192.0.2.3/120 uses a 16-byte mask, even though IP.To4
succeeds. Go [IP.Mask](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L272-L288)
discards the mapped prefix only when the mask has four bytes. -/
def network (ip : List UInt8) (v6 : Bool) (ones : Nat) : IPNet :=
  let width := if v6 then 16 else 4
  let addr := if v6 then ip else ip.drop 12
  let m := mask ones width
  have hm : m.length < 2 ^ 63 := by simp [m, width]; split <;> decide
  ⟨Slice.ofList (List.zipWith (· &&& ·) addr m) (by rw [List.length_zipWith]; omega),
    Slice.ofList m hm⟩

theorem network_sizes (ip : List UInt8) (v6 : Bool) (ones : Nat) (h : ip.length = 16) :
    (network ip v6 ones).IP.size = (network ip v6 ones).Mask.size ∧
    ((network ip v6 ones).Mask.size = 4 ∨ (network ip v6 ones).Mask.size = 16) := by
  cases v6 <;> simp [network, Slice.size, Slice.ofList, h]

/-- Go [dtoi](https://github.com/golang/go/blob/go1.24.11/src/net/parse.go#L130-L142)
must consume the entire nonempty suffix. Leading zeros are allowed.
Stopping at the address width already rules out every overflow. -/
def parts (s : GoString) : Option (GoString × Bool × Nat) := do
  let (addr, suffix, found) := Strings.cut s (GoString.ofList [47])
  guard (found && !suffix.data.isEmpty)
  let v6 := addr.data.contains 58
  let n ← (Strconv.parseDigits 10 (if v6 then 128 else 32) suffix.data.toList 0).toOption
  return (addr, v6, n)

/-- Go [net.ParseError](https://github.com/golang/go/blob/go1.24.11/src/net/net.go#L563-L575).
Go allocates a fresh *net.ParseError on failure. Err.val records its
pointer type and fields, without an address. The caller may compare
the error to nil but must not compare error identities or observe
mutations through aliases. As usual, observing Error() assumes the message
fits in a Go string. Its input bytes need not be valid UTF-8. -/
def parseError (s : GoString) : Err :=
  .val "net.ParseError" true [.str (GoString.ofString "CIDR address"), .str s] []
    ((GoString.ofString "invalid CIDR address: ").append s) none

def parse (s : GoString) : Slice UInt8 × Option IPNet × Option Err :=
  let invalid : Slice UInt8 × Option IPNet × Option Err := (default, none, some (parseError s))
  match parts s with
  | none => invalid
  | some (addr, v6, n) =>
    match h : NetIP.parse addr with
    | none => invalid
    | some ip =>
      (Slice.ofList ip (by rw [NetIP.parse_length addr ip h]; decide), some (network ip v6 n), none)

/-- Go [simpleMaskLength and IPNet.String](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L410-L519).
There are at most 129 canonical masks. Compare all bytes, also those
following a partial octet. Other masks use the unpunctuated hex form. -/
def maskSuffix (m : List UInt8) : List UInt8 :=
  match (List.range (8 * m.length + 1)).find? (fun n => mask n m.length == m) with
  | some n => Strconv.natDigits n
  | none => NetIP.maskText m

theorem maskSuffix_length (m : List UInt8) (h : m.length = 4 ∨ m.length = 16) :
    (maskSuffix m).length ≤ 32 := by
  unfold maskSuffix
  split
  · rename_i n hn
    have := List.mem_range.mp (List.mem_of_find?_eq_some hn)
    exact Nat.le_trans ((Strconv.natDigits_spec n).2.2.2 3 (by omega)) (by decide)
  · exact NetIP.maskText_length_le m h

/-- Go [networkNumberAndMask](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L456-L476)
normalizes the address to four bytes when possible and in that case
uses the last four bytes of a 16-byte mask. It does not clear host bits. -/
def text (n : Option IPNet) : List UInt8 :=
  let invalid : List UInt8 := [60, 110, 105, 108, 62]
  match n with
  | none => invalid
  | some net =>
    let raw := net.IP.data.toList
    let ip := (NetIP.to4 raw).getD raw
    let m := net.Mask.data.toList
    let m := if ip.length = 4 ∧ m.length = 16 then m.drop 12 else m
    if (ip.length = 4 ∨ ip.length = 16) ∧ ip.length = m.length then
      NetIP.text ip ++ [47] ++ maskSuffix m
    else invalid

theorem text_length (n : Option IPNet) : (text n).length ≤ 72 := by
  unfold text
  cases n with
  | none => decide
  | some net =>
    simp only
    generalize (NetIP.to4 net.IP.data.toList).getD net.IP.data.toList = ip
    generalize (if ip.length = 4 ∧ net.Mask.data.toList.length = 16 then
      net.Mask.data.toList.drop 12 else net.Mask.data.toList) = m
    split
    · rename_i h
      rw [List.length_append, List.length_append, List.length_singleton]
      have hi := NetIP.text_length_le _ h.1
      have hm := maskSuffix_length m (by rw [← h.2]; exact h.1)
      omega
    · decide

end NetCIDR

namespace Std

/-- Go [net.ParseCIDR](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L550-L568).
Status: exact for IP and network bytes, error nilness, fields and text
under parseError's ownership and size assumptions. No identity comparison. Invalid input returns nil
for both address and network. -/
def netParseCIDR (s : GoString) : GoM (Slice UInt8 × Option IPNet × Option Err) :=
  pure (NetCIDR.parse s)

@[spec] theorem netParseCIDR_spec (s : GoString) :
    ⦃ True ⦄ netParseCIDR s ⦃ fun (ip, net, e) =>
      (ip, net, e) = NetCIDR.parse s ∧
      ((ip.size = 0 ∧ net = none ∧ e = some (NetCIDR.parseError s)) ∨
        (ip.size = 16 ∧ e = none ∧ ∃ n, net = some n ∧ n.IP.size = n.Mask.size ∧
          (n.Mask.size = 4 ∨ n.Mask.size = 16))) ⦄ := by
  refine triple_pure ⟨rfl, ?_⟩
  split
  · exact .inl ⟨rfl, rfl, rfl⟩
  · rename_i addr v6 n _
    split
    · exact .inl ⟨rfl, rfl, rfl⟩
    · rename_i ip hp
      have h := NetIP.parse_length addr ip hp
      exact .inr ⟨by simp [Slice.size, Slice.ofList, h], rfl, _, rfl, NetCIDR.network_sizes ip v6 n h⟩

/-- Go [(*net.IPNet).String](https://github.com/golang/go/blob/go1.24.11/src/net/ip.go#L506-L519).
Status: exact, including a nil pointer and malformed address/mask pairs. -/
def netIPNetString (n : Option IPNet) : GoM GoString :=
  pure (GoString.ofList (NetCIDR.text n) (by have := NetCIDR.text_length n; omega))

@[spec] theorem netIPNetString_spec (n : Option IPNet) :
    ⦃ True ⦄ netIPNetString n ⦃ fun s => s.data.toList = NetCIDR.text n ∧ s.size ≤ 72 ⦄ := by
  exact triple_pure (by simp [GoString.ofList, GoString.size, NetCIDR.text_length])

end Std
end Go2Lean
