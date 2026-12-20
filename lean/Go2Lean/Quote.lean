/-
Models of the quote functions of `strconv` (issue #231).

| Go | Model |
|---|---|
| `strconv.Quote(s)`, `QuoteToASCII`, `QuoteToGraphic` | `Std.strconvQuote`, … (`Strconv.quote`: Go's `appendQuotedWith`) |
| `strconv.QuoteRune(r)`, `QuoteRuneToASCII`, `QuoteRuneToGraphic` | `Std.strconvQuoteRune`, … (`Strconv.quoteRune`) |
| `strconv.AppendQuote(dst, s)` and the other `Append` forms | `Std.strconvAppendQuote`, …: `dst`, then the quoted bytes |
| `strconv.QuotedPrefix(s)` | `Std.strconvQuotedPrefix` (`Strconv.quotedPrefix`) |
| `strconv.IsPrint(r)`, `strconv.IsGraphic(r)` | the models of `unicode.IsPrint` and `unicode.IsGraphic`, which Go defines the same way |

The shared quoting functions are in QuoteCore.lean. Their Unicode tables
come from std/unicode, including the tables used for error messages.
-/
import Go2Lean.Unquote
import Go2Lean.Gen.Unicode

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

namespace Strconv

/-- Go's `appendQuotedRuneWith` with no `dst`. -/
def quoteRune (r : Int32) (asciiOnly graphicOnly : Bool) : List UInt8 :=
  let r := if validRuneNat r.toInt.toNat ∧ 0 ≤ r.toInt then r else 0xFFFD
  39 :: (escapedRune r 39 asciiOnly graphicOnly ++ [39])

/-! ## Lemmas -/

theorem length_quote (b : Array UInt8) (q : UInt8) (a g : Bool) : 2 ≤ (quote b q a g).length := by
  simp [quote]

/-- The runes of printable ASCII text (bytes 32 to 126) are its bytes. -/
theorem isPrint_ascii : ∀ n : Nat, n < 128 → 32 ≤ n → n ≠ 127 → isPrintB (Int32.ofNat n) = true := by
  decide +kernel

/-- The UTF-8 of an ASCII rune is its byte. -/
theorem encodeRune_ascii (n : Nat) (h : n < 128) : GoString.encodeRune (Int32.ofNat n) = [UInt8.ofNat n] := by
  have e : (Int32.ofNat n).toInt = n := Int32.toInt_ofNat_of_lt (by omega)
  simp only [GoString.encodeRune, e]
  have h1 : ¬ ((n : Int) < 0 ∨ 0x10FFFF < (n : Int) ∨ (0xD800 ≤ (n : Int) ∧ (n : Int) ≤ 0xDFFF)) := by omega
  simp only [h1, ↓reduceIte, Int.toNat_natCast, h]

/-- A printable ASCII byte that is not the quote or a backslash stands for
itself. -/
theorem escapedRune_ascii (c q : UInt8) (a g : Bool) (h1 : 32 ≤ c.toNat) (h2 : c.toNat < 127)
    (hq : q.toNat < 128) (h3 : c ≠ q) (h4 : c ≠ 92) : escapedRune (Int32.ofNat c.toNat) q a g = [c] := by
  have e : (Int32.ofNat c.toNat).toInt = c.toNat := Int32.toInt_ofNat_of_lt (by omega)
  have hp := isPrint_ascii c.toNat (by omega) h1 (by omega)
  have hne : ¬ (Int32.ofNat c.toNat = Int32.ofNat q.toNat ∨ Int32.ofNat c.toNat = 92) := by
    intro hc
    rcases hc with hc | hc
    · have := congrArg Int32.toInt hc
      rw [e, Int32.toInt_ofNat_of_lt (by omega)] at this
      exact h3 (UInt8.toNat_inj.1 (by omega))
    · have := congrArg Int32.toInt hc
      rw [e, show (92 : Int32).toInt = 92 from rfl] at this
      exact h4 (UInt8.toNat_inj.1 (by simp only [UInt8.reduceToNat]; omega))
  have hc : UInt8.ofNat c.toNat = c := UInt8.ofNat_toNat
  unfold escapedRune
  rw [if_neg hne]
  cases a
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hp, Bool.true_or,
      Bool.and_self, encodeRune_ascii c.toNat (by omega), hc]
  · simp only [Bool.true_and, hp, Bool.and_true, e]
    rw [if_pos (by simp; omega)]
    simp only [Int.toNat_natCast, hc]

/-- The quoted bytes of ASCII text from byte `i`. -/
theorem flatMap_ascii (b : Array UInt8) (q : UInt8) (a g : Bool) (hq : q.toNat < 128) (i : Nat)
    (h : ∀ j (hj : j < b.size), 32 ≤ b[j].toNat ∧ b[j].toNat < 127 ∧ b[j] ≠ q ∧ b[j] ≠ 92) :
    (GoString.runesFrom b i).flatMap (quotedAt b q a g) = b.toList.drop i := by
  rw [GoString.runesFrom]
  split
  · rename_i hi
    obtain ⟨h1, h2, h3, h4⟩ := h i hi
    have ha : b[i].toNat < 128 := by omega
    have hd := GoString.decodeAt_ascii b i hi ha
    rw [hd]
    simp only [Nat.max_self, List.flatMap_cons]
    rw [flatMap_ascii b q a g hq (i + 1) h]
    have hne : ¬ Int32.ofNat b[i].toNat = 0xFFFD := by
      intro e
      have := congrArg Int32.toInt e
      rw [Int32.toInt_ofNat_of_lt (by omega)] at this
      simp at this; omega
    simp only [quotedAt, hd, escapedRune_ascii b[i] q a g h1 h2 hq h3 h4]
    rw [List.drop_eq_getElem_cons (i := i) (by simp; exact hi)]
    simp [hne]
  · rename_i hi
    simp only [List.flatMap_nil]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
termination_by b.size - i

/-- The quote of printable ASCII text with no quote and no backslash is the
text in quotes. -/
theorem quote_ascii (b : Array UInt8) (q : UInt8) (a g : Bool) (hq : q.toNat < 128)
    (h : ∀ j (hj : j < b.size), 32 ≤ b[j].toNat ∧ b[j].toNat < 127 ∧ b[j] ≠ q ∧ b[j] ≠ 92) :
    quote b q a g = q :: (b.toList ++ [q]) := by
  simp only [quote, flatMap_ascii b q a g hq 0 h, List.drop_zero]

/-! ## Length -/

theorem length_hexDigits (v k : Nat) : (hexDigits v k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hexDigits, ih]

theorem length_ite_le {α : Type} {p : Prop} [Decidable p] {x y : List α} {n : Nat}
    (hx : x.length ≤ n) (hy : y.length ≤ n) : (if p then x else y).length ≤ n := by
  split <;> assumption

theorem length_ite_ge {α : Type} {p : Prop} [Decidable p] {x y : List α} {n : Nat}
    (hx : n ≤ x.length) (hy : n ≤ y.length) : n ≤ (if p then x else y).length := by
  split <;> assumption

/-- A rune takes at most 10 bytes in a literal (`\U` and eight digits). -/
theorem length_escapedRune (r : Int32) (q : UInt8) (a g : Bool) : (escapedRune r q a g).length ≤ 10 := by
  have he := (GoString.length_encodeRune r).2
  unfold escapedRune
  repeat' (apply length_ite_le)
  all_goals simp [hexEsc, length_hexDigits]
  all_goals omega

theorem length_quotedAt (b : Array UInt8) (q : UInt8) (a g : Bool) (p : Nat × Int32) :
    (quotedAt b q a g p).length ≤ 10 := by
  unfold quotedAt
  split
  · simp [hexEsc]
  · exact length_escapedRune _ _ _ _

theorem length_flatMap_le {β γ : Type} (l : List β) (f : β → List γ) (n : Nat) (h : ∀ x, (f x).length ≤ n) :
    (l.flatMap f).length ≤ n * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := h x
    omega

/-- A literal has at most 10 bytes for each byte of the text, and the quotes. -/
theorem length_quote_le (b : Array UInt8) (q : UInt8) (a g : Bool) :
    (quote b q a g).length ≤ 10 * b.size + 2 := by
  have h1 := length_flatMap_le (GoString.runesFrom b 0) (quotedAt b q a g) 10 (length_quotedAt b q a g)
  have h2 := GoString.length_runesFrom b 0
  simp only [quote, List.length_cons, List.length_append, List.length_nil]
  have : 10 * (GoString.runesFrom b 0).length ≤ 10 * b.size := Nat.mul_le_mul_left _ (by omega)
  omega

theorem length_quoteRune_le (r : Int32) (a g : Bool) : (quoteRune r a g).length ≤ 12 := by
  simp only [quoteRune, List.length_cons, List.length_append, List.length_nil]
  have := length_escapedRune (if validRuneNat r.toInt.toNat ∧ 0 ≤ r.toInt then r else 0xFFFD) 39 a g
  omega

/-- An ASCII rune that is printable, and not a quote or a backslash, quotes to
itself. -/
theorem quoteRune_ascii (r : Int32) (a g : Bool) (h1 : 32 ≤ r.toInt) (h2 : r.toInt < 127)
    (h3 : r ≠ 39) (h4 : r ≠ 92) : quoteRune r a g = [39, UInt8.ofNat r.toInt.toNat, 39] := by
  have hv : validRuneNat r.toInt.toNat ∧ 0 ≤ r.toInt := by
    refine ⟨?_, by omega⟩
    simp only [validRuneNat, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hc : (UInt8.ofNat r.toInt.toNat).toNat = r.toInt.toNat := by
    rw [UInt8.toNat_ofNat_of_lt' (by simp only [UInt8.size]; omega)]
  have hr : Int32.ofNat (UInt8.ofNat r.toInt.toNat).toNat = r := by
    rw [hc]
    apply Int32.toInt_inj.1
    rw [Int32.toInt_ofNat_of_lt (by omega)]
    omega
  have e := escapedRune_ascii (UInt8.ofNat r.toInt.toNat) 39 a g (by omega) (by omega) (by decide)
    (fun h => h3 (by rw [← hr, h]; rfl)) (fun h => h4 (by rw [← hr, h]; rfl))
  rw [hr] at e
  simp only [quoteRune, hv, and_self, ↓reduceIte, e, List.cons_append, List.nil_append]

/-! ## Strings -/

/-- The text of a quote of `s`, as a string. -/
def quoteStr (s : GoString) (a g : Bool) : GoString := GoString.ofBytes (quote s.data 34 a g)

/-- The text of `strconv.Quote(s)`: what a contract uses. -/
@[simp, go_simp] def quoteGo (s : GoString) : GoString := quoteStr s false false

/-- The text of a quote of the rune `r`. -/
def quoteRuneStr (r : Int32) (a g : Bool) : GoString := GoString.ofBytes (quoteRune r a g)

theorem quoteStr_data (s : GoString) (a g : Bool) (h : 10 * s.data.size + 2 < 2 ^ 63) :
    (quoteStr s a g).data.toList = quote s.data 34 a g :=
  GoString.ofBytes_data (by have := length_quote_le s.data 34 a g; omega)

theorem quoteRuneStr_data (r : Int32) (a g : Bool) : (quoteRuneStr r a g).data.toList = quoteRune r a g :=
  GoString.ofBytes_data (by have := length_quoteRune_le r a g; omega)

end Strconv

namespace Std

/-- The spec of the three quotes of a string. -/
@[simp, go_simp] def QuoteSpec (s : GoString) (a g : Bool) (r : GoString) : Prop :=
  r = Strconv.quoteStr s a g ∧
  (10 * s.data.size + 2 < 2 ^ 63 → r.data.toList = Strconv.quote s.data 34 a g ∧
    2 ≤ r.data.size ∧ r.data.size ≤ 10 * s.data.size + 2) ∧
  (s.data.size + 2 < 2 ^ 63 → (∀ j (hj : j < s.data.size),
      32 ≤ s.data[j].toNat ∧ s.data[j].toNat < 127 ∧ s.data[j] ≠ 34 ∧ s.data[j] ≠ 92) →
    r.data.toList = 34 :: (s.data.toList ++ [34]))

theorem quoteSpec (s : GoString) (a g : Bool) : QuoteSpec s a g (Strconv.quoteStr s a g) := by
  refine ⟨rfl, fun hs => ?_, fun hs h => ?_⟩
  · have e := Strconv.quoteStr_data s a g hs
    have hl := Strconv.length_quote_le s.data 34 a g
    have h2 := Strconv.length_quote s.data 34 a g
    have hsz : (Strconv.quoteStr s a g).data.size = (Strconv.quote s.data 34 a g).length := by
      rw [← e]; simp
    exact ⟨e, by omega, by omega⟩
  · have e := Strconv.quote_ascii s.data 34 a g (by decide) h
    have hl : (34 :: (s.data.toList ++ [34])).length < 2 ^ 63 := by simp; omega
    simp only [Strconv.quoteStr, e]
    exact GoString.ofBytes_data hl

/-- The bytes of a string in quotes, one by one. -/
theorem quoted_bytes (s r : GoString) (q : UInt8) (h : r.data.toList = q :: (s.data.toList ++ [q])) :
    r.data.size = s.data.size + 2 ∧ r.data[0]! = q ∧ r.data[s.data.size + 1]! = q ∧
      ∀ k, k < s.data.size → r.data[k + 1]! = s.data[k]! := by
  have hs : r.data.size = s.data.size + 2 := by
    have := congrArg List.length h; simp at this; omega
  refine ⟨hs, ?_, ?_, fun k hk => ?_⟩
  · rw [getElem!_pos r.data 0 (by omega), ← Array.getElem_toList]; simp [h]
  · rw [getElem!_pos r.data _ (by omega), ← Array.getElem_toList]
    simp only [h]
    rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
    simp
  · rw [getElem!_pos r.data _ (by omega), getElem!_pos s.data _ hk, ← Array.getElem_toList,
      ← Array.getElem_toList]
    simp only [h]
    rw [List.getElem_cons_succ, List.getElem_append_left (by simpa using hk)]

/-- Go `strconv.Quote(s)`.
[Go 1.27.4, quote.go:121–123](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L121-L123).
Status: assumption (Unicode 17 tables). -/
def strconvQuote (s : GoString) : GoM GoString := pure (Strconv.quoteStr s false false)

/-- Go `strconv.QuoteToASCII(s)`.
[Go 1.27.4, quote.go:134–136](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L134-L136).
Status: exact. -/
def strconvQuoteToASCII (s : GoString) : GoM GoString := pure (Strconv.quoteStr s true false)

/-- Go `strconv.QuoteToGraphic(s)`.
[Go 1.27.4, quote.go:148–150](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L148-L150).
Status: assumption (Unicode 17 tables). -/
def strconvQuoteToGraphic (s : GoString) : GoM GoString := pure (Strconv.quoteStr s false true)

/-- `strconv.Quote`: Go's text; printable ASCII with no quote or backslash is
the text in quotes. -/
@[spec] theorem strconvQuote_spec (s : GoString) :
    ⦃ True ⦄ strconvQuote s ⦃ fun r => QuoteSpec s false false r ⦄ := triple_pure (quoteSpec s false false)

@[spec] theorem strconvQuoteToASCII_spec (s : GoString) :
    ⦃ True ⦄ strconvQuoteToASCII s ⦃ fun r => QuoteSpec s true false r ⦄ := triple_pure (quoteSpec s true false)

@[spec] theorem strconvQuoteToGraphic_spec (s : GoString) :
    ⦃ True ⦄ strconvQuoteToGraphic s ⦃ fun r => QuoteSpec s false true r ⦄ := triple_pure (quoteSpec s false true)

/-- The spec of the three quotes of a rune. -/
@[simp, go_simp] def QuoteRuneSpec (c : Int32) (a g : Bool) (r : GoString) : Prop :=
  r = Strconv.quoteRuneStr c a g ∧ r.data.toList = Strconv.quoteRune c a g ∧ 3 ≤ r.data.size ∧
  r.data.size ≤ 12 ∧
  (32 ≤ c.toInt → c.toInt < 127 → c.toInt ≠ 39 → c.toInt ≠ 92 →
    r.data.size = 3 ∧ r.data[0]! = 39 ∧ r.data[1]! = UInt8.ofNat c.toInt.toNat ∧ r.data[2]! = 39)

theorem quoteRuneSpec (c : Int32) (a g : Bool) : QuoteRuneSpec c a g (Strconv.quoteRuneStr c a g) := by
  have hd := Strconv.quoteRuneStr_data c a g
  have hl := Strconv.length_quoteRune_le c a g
  have hsz : (Strconv.quoteRuneStr c a g).data.size = (Strconv.quoteRune c a g).length := by
    rw [← hd]; simp
  have h3 : 3 ≤ (Strconv.quoteRune c a g).length := by
    simp only [Strconv.quoteRune, List.length_cons, List.length_append, List.length_singleton, List.length_nil]
    have : 1 ≤ (Strconv.escapedRune (if Strconv.validRuneNat c.toInt.toNat ∧ 0 ≤ c.toInt then c else 0xFFFD)
        39 a g).length := by
      have he := (GoString.length_encodeRune (if Strconv.validRuneNat c.toInt.toNat ∧ 0 ≤ c.toInt then c
        else 0xFFFD)).1
      unfold Strconv.escapedRune
      repeat' (apply Strconv.length_ite_ge)
      all_goals simp [Strconv.hexEsc, Strconv.length_hexDigits]
      all_goals omega
    omega
  refine ⟨rfl, hd, by omega, by omega, fun h1 h2 h3 h4 => ?_⟩
  have ne39 : c ≠ 39 := fun e => h3 (by rw [e]; rfl)
  have ne92 : c ≠ 92 := fun e => h4 (by rw [e]; rfl)
  have e := Strconv.quoteRune_ascii c a g h1 h2 ne39 ne92
  rw [e] at hd
  have hs : (Strconv.quoteRuneStr c a g).data.size = 3 := by
    have := congrArg List.length hd; simp at this; omega
  have g0 : ∀ k (hk : k < 3), (Strconv.quoteRuneStr c a g).data[k]! =
      [39, UInt8.ofNat c.toInt.toNat, 39][k]'(by simpa using hk) := by
    intro k hk
    rw [getElem!_pos _ k (by omega), ← Array.getElem_toList]
    simp only [hd]
  exact ⟨hs, by rw [g0 0 (by omega)]; rfl, by rw [g0 1 (by omega)]; rfl, by rw [g0 2 (by omega)]; rfl⟩

/-- Go `strconv.QuoteRune(r)`.
[Go 1.27.4, quote.go:163–165](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L163-L165).
Status: assumption (Unicode 17 tables). -/
def strconvQuoteRune (c : Int32) : GoM GoString := pure (Strconv.quoteRuneStr c false false)

/-- Go `strconv.QuoteRuneToASCII(r)`.
[Go 1.27.4, quote.go:179–181](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L179-L181).
Status: exact. -/
def strconvQuoteRuneToASCII (c : Int32) : GoM GoString := pure (Strconv.quoteRuneStr c true false)

/-- Go `strconv.QuoteRuneToGraphic(r)`.
[Go 1.27.4, quote.go:195–197](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L195-L197).
Status: assumption (Unicode 17 tables). -/
def strconvQuoteRuneToGraphic (c : Int32) : GoM GoString := pure (Strconv.quoteRuneStr c false true)

@[spec] theorem strconvQuoteRune_spec (c : Int32) :
    ⦃ True ⦄ strconvQuoteRune c ⦃ fun r => QuoteRuneSpec c false false r ⦄ := triple_pure (quoteRuneSpec c false false)

@[spec] theorem strconvQuoteRuneToASCII_spec (c : Int32) :
    ⦃ True ⦄ strconvQuoteRuneToASCII c ⦃ fun r => QuoteRuneSpec c true false r ⦄ :=
  triple_pure (quoteRuneSpec c true false)

@[spec] theorem strconvQuoteRuneToGraphic_spec (c : Int32) :
    ⦃ True ⦄ strconvQuoteRuneToGraphic c ⦃ fun r => QuoteRuneSpec c false true r ⦄ :=
  triple_pure (quoteRuneSpec c false true)

/-! ## The Append forms -/

/-- Go's `appendQuotedWith(dst, s, '"', a, g)`. -/
def appendQuoted (dst : Slice UInt8) (s : GoString) (a g : Bool) : GoM (Slice UInt8) :=
  dst.pushAll (GoString.toSlice (Strconv.quoteStr s a g))

/-- Go's `appendQuotedRuneWith(dst, r, '\'', a, g)`. -/
def appendQuotedRune (dst : Slice UInt8) (c : Int32) (a g : Bool) : GoM (Slice UInt8) :=
  dst.pushAll (GoString.toSlice (Strconv.quoteRuneStr c a g))

/-- Exact append outcome for all three string modes, including destinations
that fit the actual output but fail the conservative ten-bytes-per-byte bound
in the registered spec. The slice model panics on a size overflow. -/
theorem appendQuoted_exact (dst : Slice UInt8) (s : GoString) (a g : Bool) :
    appendQuoted dst s a g =
      if h : dst.size + (Strconv.quoteStr s a g).data.size < 2 ^ 63 then
        pure ⟨dst.data ++ (Strconv.quoteStr s a g).data, by simpa using h⟩
      else throw (.panic "out of memory") := by
  unfold appendQuoted Slice.pushAll
  rfl

/-- As for strings, rune appends depend on the actual number of quoted bytes. -/
theorem appendQuotedRune_exact (dst : Slice UInt8) (c : Int32) (a g : Bool) :
    appendQuotedRune dst c a g =
      if h : dst.size + (Strconv.quoteRuneStr c a g).data.size < 2 ^ 63 then
        pure ⟨dst.data ++ (Strconv.quoteRuneStr c a g).data, by simpa using h⟩
      else throw (.panic "out of memory") := by
  unfold appendQuotedRune Slice.pushAll
  rfl

theorem appendQuoted_spec (dst : Slice UInt8) (s : GoString) (a g : Bool) :
    ⦃ dst.size + 10 * s.data.size + 2 < 2 ^ 63 ⦄ appendQuoted dst s a g
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quote s.data 34 a g ∧ dst.size + 2 ≤ r.size ∧
        r.size ≤ dst.size + 10 * s.data.size + 2 ⦄ := by
  apply triple_of; intro hd
  have e := Strconv.quoteStr_data s a g (by omega)
  have hl := Strconv.length_quote_le s.data 34 a g
  have h2 := Strconv.length_quote s.data 34 a g
  have hlen : (Strconv.quoteStr s a g).data.size = (Strconv.quote s.data 34 a g).length := by
    rw [← e]; simp
  have ht : (GoString.toSlice (Strconv.quoteStr s a g)).size = (Strconv.quoteStr s a g).data.size := rfl
  have hd' : dst.size = dst.data.size := rfl
  have hs : dst.size + (GoString.toSlice (Strconv.quoteStr s a g)).size < 2 ^ 63 := by omega
  refine ⟨_, Slice.pushAll_eq _ _ hs, ?_, ?_, ?_⟩
  · show (dst.data ++ (Strconv.quoteStr s a g).data).toList = _
    simp [e]
  · show dst.size + 2 ≤ (dst.data ++ (Strconv.quoteStr s a g).data).size
    rw [Array.size_append]
    omega
  · show (dst.data ++ (Strconv.quoteStr s a g).data).size ≤ _
    rw [Array.size_append]
    omega

theorem appendQuotedRune_spec (dst : Slice UInt8) (c : Int32) (a g : Bool) :
    ⦃ dst.size + 12 < 2 ^ 63 ⦄ appendQuotedRune dst c a g
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quoteRune c a g ∧ dst.size + 3 ≤ r.size ∧
        r.size ≤ dst.size + 12 ⦄ := by
  apply triple_of; intro hd
  obtain ⟨_, e, h3, h12, _⟩ := quoteRuneSpec c a g
  have hs : dst.size + (GoString.toSlice (Strconv.quoteRuneStr c a g)).size < 2 ^ 63 := by
    have : (GoString.toSlice (Strconv.quoteRuneStr c a g)).size = (Strconv.quoteRuneStr c a g).data.size := rfl
    omega
  refine ⟨_, Slice.pushAll_eq _ _ hs, ?_, ?_, ?_⟩
  · show (dst.data ++ (Strconv.quoteRuneStr c a g).data).toList = _
    simp [e]
  · show dst.size + 3 ≤ (dst.data ++ (Strconv.quoteRuneStr c a g).data).size
    simp only [Slice.size_eq, Array.size_append]
    omega
  · show (dst.data ++ (Strconv.quoteRuneStr c a g).data).size ≤ _
    simp only [Slice.size_eq, Array.size_append]
    omega

/-- Go `strconv.AppendQuote(dst, s)`.
[Go 1.27.4, quote.go:127–129](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L127-L129).
Status: assumption (Unicode 17 tables). -/
def strconvAppendQuote (dst : Slice UInt8) (s : GoString) : GoM (Slice UInt8) := appendQuoted dst s false false
/-- Go `strconv.AppendQuoteToASCII(dst, s)`.
[Go 1.27.4, quote.go:140–142](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L140-L142).
Status: exact. -/
def strconvAppendQuoteToASCII (dst : Slice UInt8) (s : GoString) : GoM (Slice UInt8) := appendQuoted dst s true false
/-- Go `strconv.AppendQuoteToGraphic(dst, s)`.
[Go 1.27.4, quote.go:154–156](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L154-L156).
Status: assumption (Unicode 17 tables). -/
def strconvAppendQuoteToGraphic (dst : Slice UInt8) (s : GoString) : GoM (Slice UInt8) := appendQuoted dst s false true
/-- Go `strconv.AppendQuoteRune(dst, r)`.
[Go 1.27.4, quote.go:169–171](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L169-L171).
Status: assumption (Unicode 17 tables). -/
def strconvAppendQuoteRune (dst : Slice UInt8) (c : Int32) : GoM (Slice UInt8) := appendQuotedRune dst c false false
/-- Go `strconv.AppendQuoteRuneToASCII(dst, r)`.
[Go 1.27.4, quote.go:185–187](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L185-L187).
Status: exact. -/
def strconvAppendQuoteRuneToASCII (dst : Slice UInt8) (c : Int32) : GoM (Slice UInt8) := appendQuotedRune dst c true false
/-- Go `strconv.AppendQuoteRuneToGraphic(dst, r)`.
[Go 1.27.4, quote.go:201–203](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L201-L203).
Status: assumption (Unicode 17 tables). -/
def strconvAppendQuoteRuneToGraphic (dst : Slice UInt8) (c : Int32) : GoM (Slice UInt8) :=
  appendQuotedRune dst c false true

@[spec] theorem strconvAppendQuote_spec (dst : Slice UInt8) (s : GoString) :
    ⦃ dst.size + 10 * s.data.size + 2 < 2 ^ 63 ⦄ strconvAppendQuote dst s
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quote s.data 34 false false ∧ dst.size + 2 ≤ r.size ∧
        r.size ≤ dst.size + 10 * s.data.size + 2 ⦄ :=
  appendQuoted_spec dst s false false
@[spec] theorem strconvAppendQuoteToASCII_spec (dst : Slice UInt8) (s : GoString) :
    ⦃ dst.size + 10 * s.data.size + 2 < 2 ^ 63 ⦄ strconvAppendQuoteToASCII dst s
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quote s.data 34 true false ∧ dst.size + 2 ≤ r.size ∧
        r.size ≤ dst.size + 10 * s.data.size + 2 ⦄ :=
  appendQuoted_spec dst s true false
@[spec] theorem strconvAppendQuoteToGraphic_spec (dst : Slice UInt8) (s : GoString) :
    ⦃ dst.size + 10 * s.data.size + 2 < 2 ^ 63 ⦄ strconvAppendQuoteToGraphic dst s
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quote s.data 34 false true ∧ dst.size + 2 ≤ r.size ∧
        r.size ≤ dst.size + 10 * s.data.size + 2 ⦄ :=
  appendQuoted_spec dst s false true
@[spec] theorem strconvAppendQuoteRune_spec (dst : Slice UInt8) (c : Int32) :
    ⦃ dst.size + 12 < 2 ^ 63 ⦄ strconvAppendQuoteRune dst c
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quoteRune c false false ∧ dst.size + 3 ≤ r.size ∧
        r.size ≤ dst.size + 12 ⦄ :=
  appendQuotedRune_spec dst c false false
@[spec] theorem strconvAppendQuoteRuneToASCII_spec (dst : Slice UInt8) (c : Int32) :
    ⦃ dst.size + 12 < 2 ^ 63 ⦄ strconvAppendQuoteRuneToASCII dst c
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quoteRune c true false ∧ dst.size + 3 ≤ r.size ∧
        r.size ≤ dst.size + 12 ⦄ :=
  appendQuotedRune_spec dst c true false
@[spec] theorem strconvAppendQuoteRuneToGraphic_spec (dst : Slice UInt8) (c : Int32) :
    ⦃ dst.size + 12 < 2 ^ 63 ⦄ strconvAppendQuoteRuneToGraphic dst c
    ⦃ fun r => r.data.toList = dst.data.toList ++ Strconv.quoteRune c false true ∧ dst.size + 3 ≤ r.size ∧
        r.size ≤ dst.size + 12 ⦄ :=
  appendQuotedRune_spec dst c false true

/-! ## QuotedPrefix -/

theorem ofBytes_prefix (l t : List UInt8) (ht : t.length < 2 ^ 63) (h : l <+: t) :
    (GoString.ofBytes l).data.toList <+: t := by
  rw [GoString.ofBytes_data (Nat.lt_of_le_of_lt h.length_le ht)]
  exact h

/-- Go `strconv.QuotedPrefix(s)`.
[Go 1.27.4, quote.go:368–371](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L368-L371).
Status: exact. -/
def strconvQuotedPrefix (s : GoString) : GoM (GoString × Option Err) :=
  pure (match Strconv.quotedPrefix s.data.toList with
    | some p => (GoString.ofBytes p, none)
    | none => (GoString.ofBytes [], Strconv.errSyntax))

/-- Return the original bytes through the closing delimiter, including
escape sequences and any carriage returns omitted from the decoded value. -/
theorem strconvQuotedPrefix_exact (s : GoString) :
    ⦃ True ⦄ strconvQuotedPrefix s
    ⦃ fun r => match Strconv.unquoteRem s.data.toList with
        | some (_, rest) => r.2 = none ∧
            r.1.data.toList = s.data.toList.take (s.data.toList.length - rest.length)
        | none => r = (GoString.ofBytes [], Strconv.errSyntax) ⦄ := by
  refine triple_pure ?_
  unfold Strconv.quotedPrefix
  cases Strconv.unquoteRem s.data.toList with
  | none => rfl
  | some p =>
    obtain ⟨out, rest⟩ := p
    refine ⟨rfl, GoString.ofBytes_data ?_⟩
    have := s.size_lt
    simp only [List.length_take, Array.length_toList]
    omega

/-- `strconv.QuotedPrefix`: the result is a prefix of `s`; an error gives ""
and `ErrSyntax`. -/
@[spec] theorem strconvQuotedPrefix_spec (s : GoString) :
    ⦃ True ⦄ strconvQuotedPrefix s
    ⦃ fun r => (r.2 = none ∨ r.2 = Strconv.errSyntax) ∧ (r.2 ≠ none → r.1.data.size = 0) ∧
        r.1.data.toList <+: s.data.toList ∧ r.1.data.size ≤ s.data.size ⦄ := by
  have hs := s.size_lt
  suffices h : ∀ r : GoString × Option Err, (r.2 = none ∨ r.2 = Strconv.errSyntax) →
      (r.2 ≠ none → r.1.data.size = 0) → r.1.data.toList <+: s.data.toList →
      (r.2 = none ∨ r.2 = Strconv.errSyntax) ∧ (r.2 ≠ none → r.1.data.size = 0) ∧
        r.1.data.toList <+: s.data.toList ∧ r.1.data.size ≤ s.data.size by
    refine triple_pure (h _ ?_ ?_ ?_)
    · split <;> simp
    · split
      · simp
      · intro; simp [GoString.ofBytes]
    · split
      · rename_i p h
        simp only [Strconv.quotedPrefix, Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h
        exact ofBytes_prefix _ _ (by simp; omega) (List.take_prefix _ _)
      · simp [GoString.ofBytes]
  intro r h1 h2 h3
  refine ⟨h1, h2, h3, ?_⟩
  have := h3.length_le
  simpa using this

end Std

end Go2Lean
