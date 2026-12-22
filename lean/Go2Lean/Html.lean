import Go2Lean.Strings

open Std.WP

namespace Go2Lean

namespace Html

private def escapeByte (b : UInt8) : List UInt8 :=
  match b.toNat with
  | 0x26 => "&amp;".toUTF8.toList
  | 0x27 => "&#39;".toUTF8.toList
  | 0x3c => "&lt;".toUTF8.toList
  | 0x3e => "&gt;".toUTF8.toList
  | 0x22 => "&#34;".toUTF8.toList
  | _ => [b]

/-- Replace each original byte in order. Replacement bytes are emitted directly. -/
def escapeBytes (s : List UInt8) : List UInt8 := s.flatMap escapeByte

theorem escapeBytes_length_le (s : List UInt8) : (escapeBytes s).length ≤ 5 * s.length := by
  induction s with
  | nil => simp [escapeBytes]
  | cons b s ih =>
    have hb : (escapeByte b).length ≤ 5 := by
      unfold escapeByte
      split <;> first | decide +kernel | simp
    simp only [escapeBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

end Html

namespace Std

/-- Go `html.EscapeString(s)`.
[Go 1.24.11, src/html/escape.go:166–180](https://github.com/golang/go/blob/go1.24.11/src/html/escape.go#L166-L180).
Status: exact for representable results. -/
def htmlEscapeString (s : GoString) : GoM GoString :=
  pure (GoString.ofBytes (Html.escapeBytes s.data.toList))

@[spec] theorem htmlEscapeString_spec (s : GoString) :
    ⦃ (Html.escapeBytes s.data.toList).length < 2 ^ 63 ⦄ htmlEscapeString s
    ⦃ fun r => r.data.toList = Html.escapeBytes s.data.toList ⦄ := by
  vcgen [htmlEscapeString]
  exact GoString.ofBytes_data (by assumption)

end Std

end Go2Lean
