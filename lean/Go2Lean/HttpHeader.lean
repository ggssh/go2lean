import Go2Lean.Strings

open Std.WP

namespace Go2Lean

namespace HttpHeader

private def upper (b : UInt8) : Bool := 65 ≤ b && b ≤ 90

private def lower (b : UInt8) : Bool := 97 ≤ b && b ≤ 122

private def tokenByte (b : UInt8) : Bool :=
  upper b || lower b || (48 ≤ b && b ≤ 57) || "!#$%&'*+-.^_`|~".toUTF8.toList.contains b

private def canonicalToken (capitalize : Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    let c := if capitalize && lower b then b - 32 else if !capitalize && upper b then b + 32 else b
    c :: canonicalToken (b == 45) rest

private theorem canonicalToken_length (capitalize : Bool) (bs : List UInt8) :
    (canonicalToken capitalize bs).length = bs.length := by
  induction bs generalizing capitalize with
  | nil => rfl
  | cons b rest ih => simp [canonicalToken, ih]

/-- Change ASCII letter case at the start and after `-`. Preserve the whole input if any byte is outside the HTTP token alphabet. -/
def canonicalBytes (bs : List UInt8) : List UInt8 :=
  if bs.all tokenByte then canonicalToken true bs else bs

theorem canonicalBytes_length (bs : List UInt8) : (canonicalBytes bs).length = bs.length := by
  unfold canonicalBytes
  split <;> simp [canonicalToken_length]

/-- Pure form used for closed package initializers. -/
def canonicalKey (s : GoString) : GoString := GoString.ofBytes (canonicalBytes s.data.toList)

theorem canonicalKey_data (s : GoString) :
    (canonicalKey s).data.toList = canonicalBytes s.data.toList :=
  GoString.ofBytes_data (by simpa [canonicalBytes_length] using s.size_lt)

end HttpHeader

namespace Std

/-- Go `http.CanonicalHeaderKey(s)`.
[Go 1.24.11, src/net/http/header.go:227–234](https://github.com/golang/go/blob/go1.24.11/src/net/http/header.go#L227-L234)
delegates to [src/net/textproto/reader.go:652–710 and 747–793](https://github.com/golang/go/blob/go1.24.11/src/net/textproto/reader.go#L652-L793).
Go also interns common keys through a `sync.Once` cache. The cache preserves the result bytes.
Status: exact. -/
def httpCanonicalHeaderKey (s : GoString) : GoM GoString := pure (HttpHeader.canonicalKey s)

@[spec] theorem httpCanonicalHeaderKey_spec (s : GoString) :
    ⦃ True ⦄ httpCanonicalHeaderKey s
    ⦃ fun r => r.data.toList = HttpHeader.canonicalBytes s.data.toList ⦄ := by
  vcgen [httpCanonicalHeaderKey]
  exact HttpHeader.canonicalKey_data s

end Std

end Go2Lean
