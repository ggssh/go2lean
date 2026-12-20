/-
Models of `strconv.Unquote`, `strconv.UnquoteChar` and
`strconv.CanBackquote` (issue #229).

| Go | Model |
|---|---|
| `strconv.Unquote(s)` | `Std.strconvUnquote` (`Strconv.unquote`: Go's `unquote`) |
| `strconv.UnquoteChar(s, quote)` | `Std.strconvUnquoteChar` (`Strconv.unquoteChar`) |
| `strconv.CanBackquote(s)` | `Std.strconvCanBackquote` (`Strconv.canBackquote`) |

The shared parser follows [Go 1.27.4 unquote](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L391-L491).
The models follow Go's code byte by byte, on the list of the bytes of the
string: the quote forms, the escapes, the check of UTF-8 in a literal
without escapes, and the bytes that a rune that is not valid UTF-8 gives
(U+FFFD) in a literal with escapes.
-/
import Go2Lean.StringsFunc
import Go2Lean.State

open Std.WP

set_option linter.unusedSectionVars false

namespace Go2Lean

namespace GoString

/-- A byte below 0x80 is a rune of one byte. -/
theorem decodeAt_ascii (b : Array UInt8) (j : Nat) (hj : j < b.size) (h : b[j].toNat < 128) :
    decodeAt b j = (Int32.ofNat b[j].toNat, 1) := by
  unfold decodeAt
  have : (b.getD (j + 0) 0) = b[j] := by simp [Array.getD, hj]
  simp only [this, h, ↓reduceIte]

/-- The bytes of a rune after its first are continuation bytes, 0x80 or more. -/
theorem decodeAt_cont (b : Array UInt8) (i k : Nat) (hk0 : 0 < k) (hk : k < (decodeAt b i).2) :
    i + k < b.size ∧ 128 ≤ (b.getD (i + k) 0).toNat := by
  unfold decodeAt at hk
  simp only [] at hk
  repeat' split at hk
  all_goals first
    | (simp at hk; omega)
    | skip
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    first
      | (have : k = 1 := by omega
         subst this; omega)
      | (have : k = 1 ∨ k = 2 := by omega
         rcases this with rfl | rfl <;> omega)
      | (have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
         rcases this with rfl | rfl | rfl <;> omega)

/-- A byte below 0x80 at or after `i` starts a rune of `runesFrom b i`. -/
theorem mem_runesFrom_ascii (b : Array UInt8) (i j : Nat) (hij : i ≤ j) (hj : j < b.size)
    (h : b[j].toNat < 128) : (j, Int32.ofNat b[j].toNat) ∈ runesFrom b i := by
  rw [runesFrom]
  have hi : i < b.size := by omega
  simp only [hi, ↓reduceDIte, List.mem_cons]
  by_cases e : i = j
  · subst e; left; rw [decodeAt_ascii b i hj h]
  · right
    apply mem_runesFrom_ascii b _ j _ hj h
    refine Classical.byContradiction fun hlt => ?_
    have hw : 1 ≤ max (decodeAt b i).2 1 := Nat.le_max_right _ _
    have hk : j - i < (decodeAt b i).2 := by
      have : max (decodeAt b i).2 1 = (decodeAt b i).2 ∨ (decodeAt b i).2 < 1 := by omega
      omega
    have hc := (decodeAt_cont b i (j - i) (by omega) hk).2
    have e2 : i + (j - i) = j := by omega
    have hgd : (b.getD j 0) = b[j] := by simp [Array.getD, hj]
    rw [e2, hgd] at hc
    omega
termination_by b.size - i
decreasing_by have : 1 ≤ max (decodeAt b i).2 1 := Nat.le_max_right _ _; omega

/-- Two strings with the same bytes are equal. -/
theorem eq_of_toList {a b : GoString} (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  simp only [GoString.mk.injEq]
  exact Array.ext' h

/-- A fact about each byte, by index as a contract states it, is a fact about
each byte of the list. -/
theorem forall_mem_of_index {s : GoString} {P : UInt8 → Prop}
    (h : ∀ i : Int, 0 ≤ i ∧ i < s.data.size → P s.data[i.toNat]!) : ∀ x ∈ s.data.toList, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < s.data.size := by simpa using hi
  have := h i ⟨by omega, by omega⟩
  simpa [getElem!_pos, hi'] using this

end GoString

namespace Strconv

/-! ## UnquoteChar -/

/-- Go's `unhex`: the value of a hex digit. -/
def unhex (c : UInt8) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- Go's loop `v = v<<4 | x` over hex digits. -/
def hexValue : List UInt8 → Nat → Option Nat
  | [], v => some v
  | c :: cs, v => match unhex c with
    | none => none
    | some x => hexValue cs (v * 16 + x)

/-- Go's loop `v = (v << 3) | x` over octal digits. -/
def octValue : List UInt8 → Nat → Option Nat
  | [], v => some v
  | c :: cs, v => if 48 ≤ c.toNat ∧ c.toNat ≤ 55 then octValue cs (v * 8 + (c.toNat - 48)) else none

/-- The number of hex digits of `\x`, `\u` and `\U`. -/
def hexLen (e : UInt8) : Nat := if e = 120 then 2 else if e = 117 then 4 else 8

/-- The escapes `\x`, `\u` and `\U`, after the letter `e`. -/
def hexEscape (e : UInt8) (t : List UInt8) : Option (Int32 × Bool × List UInt8) :=
  if t.length < hexLen e then none
  else match hexValue (t.take (hexLen e)) 0 with
    | none => none
    | some v =>
      if e = 120 then some (Int32.ofNat v, false, t.drop (hexLen e))
      else if validRuneNat v then some (Int32.ofNat v, true, t.drop (hexLen e)) else none

/-- The octal escapes, after the first digit `e`. -/
def octEscape (e : UInt8) (t : List UInt8) : Option (Int32 × Bool × List UInt8) :=
  if t.length < 2 then none
  else match octValue (t.take 2) (e.toNat - 48) with
    | none => none
    | some v => if 255 < v then none else some (Int32.ofNat v, false, t.drop 2)

theorem hexEscape_tail (e : UInt8) (t t2 : List UInt8) (r : Int32) (mb : Bool)
    (h : hexEscape e t = some (r, mb, t2)) : t2.length ≤ t.length := by
  unfold hexEscape at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h; simp
      · split at h
        · cases h; simp
        · cases h

theorem octEscape_tail (e : UInt8) (t t2 : List UInt8) (r : Int32) (mb : Bool)
    (h : octEscape e t = some (r, mb, t2)) : t2.length ≤ t.length := by
  unfold octEscape at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp

/-- An escape, after the backslash and the byte `e`. -/
def escapeChar (e : UInt8) (t : List UInt8) (quote : UInt8) : Option (Int32 × Bool × List UInt8) :=
  if e = 97 then some (7, false, t)
  else if e = 98 then some (8, false, t)
  else if e = 102 then some (12, false, t)
  else if e = 110 then some (10, false, t)
  else if e = 114 then some (13, false, t)
  else if e = 116 then some (9, false, t)
  else if e = 118 then some (11, false, t)
  else if e = 120 ∨ e = 117 ∨ e = 85 then hexEscape e t
  else if 48 ≤ e.toNat ∧ e.toNat ≤ 55 then octEscape e t
  else if e = 92 then some (92, false, t)
  else if e = 39 ∨ e = 34 then (if e ≠ quote then none else some (Int32.ofNat e.toNat, false, t))
  else none

theorem escapeChar_tail (e : UInt8) (t t2 : List UInt8) (quote : UInt8) (r : Int32) (mb : Bool)
    (h : escapeChar e t quote = some (r, mb, t2)) : t2.length ≤ t.length := by
  rw [escapeChar] at h
  by_cases a : e = 97
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 98
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 102
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 110
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 114
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 116
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 118
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 120 ∨ e = 117 ∨ e = 85
  · rw [if_pos a] at h; exact hexEscape_tail _ _ _ _ _ h
  rw [if_neg a] at h
  by_cases a : 48 ≤ e.toNat ∧ e.toNat ≤ 55
  · rw [if_pos a] at h; exact octEscape_tail _ _ _ _ _ h
  rw [if_neg a] at h
  by_cases a : e = 92
  · rw [if_pos a] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h
  by_cases a : e = 39 ∨ e = 34
  · rw [if_pos a] at h
    by_cases b : e ≠ quote
    · rw [if_pos b] at h; cases h
    · rw [if_neg b] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, _, rfl⟩ := h; simp
  rw [if_neg a] at h; cases h

/-- Go `strconv.UnquoteChar(s, quote)` on the bytes of `s`: the value, whether
it is a multibyte rune, and the tail; `none` for `ErrSyntax`. -/
def unquoteChar (s : List UInt8) (quote : UInt8) : Option (Int32 × Bool × List UInt8) :=
  match s with
  | [] => none
  | c :: rest =>
    if c = quote ∧ (quote = 39 ∨ quote = 34) then none
    else if 128 ≤ c.toNat then
      let d := GoString.decodeAt s.toArray 0
      some (d.1, true, s.drop d.2)
    else if c ≠ 92 then some (Int32.ofNat c.toNat, false, rest)
    else match rest with
      | [] => none
      | e :: t => escapeChar e t quote

/-- A character that `UnquoteChar` reads takes at least one byte. -/
theorem unquoteChar_tail (s : List UInt8) (quote : UInt8) (r : Int32) (mb : Bool) (t : List UInt8)
    (h : unquoteChar s quote = some (r, mb, t)) : t.length < s.length := by
  unfold unquoteChar at h
  split at h
  · simp at h
  · rename_i c rest
    have hw := (GoString.decodeAt_width (c :: rest).toArray 0 (by simp)).1
    by_cases h1 : c = quote ∧ (quote = 39 ∨ quote = 34)
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : 128 ≤ c.toNat
    · rw [if_pos h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      simp; omega
    rw [if_neg h2] at h
    by_cases h3 : c ≠ 92
    · rw [if_pos h3] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      simp
    rw [if_neg h3] at h
    cases rest with
    | nil => cases h
    | cons e t' =>
      have := escapeChar_tail _ _ _ _ _ _ h
      simp; omega

/-! ## Unquote -/

/-- The bytes that `unquote` appends for a character: one byte for a value
below 0x80 or from a byte escape, else the UTF-8 of the rune. -/
def runeBytes (r : Int32) (mb : Bool) : List UInt8 :=
  if r.toInt < 128 || !mb then [UInt8.ofNat r.toInt.toNat] else GoString.encodeRune r

/-- The bytes before the first `q`, and the bytes after it. -/
def breakAt (q : UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c :: cs => if c = q then some ([], cs) else (breakAt q cs).map fun p => (c :: p.1, p.2)

theorem breakAt_append (q : UInt8) (t rest : List UInt8) (ht : q ∉ t) :
    breakAt q (t ++ q :: rest) = some (t, rest) := by
  induction t with
  | nil => simp [breakAt]
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at ht
    simp [breakAt, Ne.symm ht.1, ih ht.2]

/-- Go `utf8.Valid`: each rune is valid, so no rune decodes to U+FFFD with a
width of one byte. -/
def validUtf8 (b : List UInt8) : Bool :=
  (GoString.runesFrom b.toArray 0).all fun p =>
    !((GoString.decodeAt b.toArray p.1).2 == 1 && (GoString.decodeAt b.toArray p.1).1 == 0xFFFD)

theorem validUtf8_ascii (b : List UInt8) (h : ∀ x ∈ b, x.toNat < 128) : validUtf8 b = true := by
  simp only [validUtf8, List.all_eq_true]
  intro p hp
  have hlt := (Strings.runesFrom_lt b.toArray 0 p hp).2
  have hmem : b.toArray[p.1] ∈ b := by simp
  have ha := h _ hmem
  rw [GoString.decodeAt_ascii b.toArray p.1 hlt ha]
  have key : ∀ x : UInt8, x.toNat < 128 → Int32.ofNat x.toNat ≠ 0xFFFD := by decide
  have := key _ ha
  simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  exact this

/-- The check of a literal without escapes in Go's `unquote`: valid UTF-8 for
`"`, one rune for `'` (or none). -/
def fastValid (quote : UInt8) (inner : List UInt8) : Bool :=
  if quote = 34 then validUtf8 inner
  else match inner with
    | [] => true
    | _ => let d := GoString.decodeAt inner.toArray 0
      d.2 == inner.length && !(d.1 == 0xFFFD && d.2 == 1)

/-- Go's loop over the characters of a `"` literal, after its first quote:
the bytes, and the bytes after the last quote. -/
def unquoteLoop (quote : UInt8) : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, _, _ => none
  | fuel + 1, s, acc =>
    match s with
    | [] => none
    | c :: rest =>
      if c = quote then some (acc, rest)
      else if c = 10 then none
      else match unquoteChar s quote with
        | none => none
        | some (r, mb, t) => unquoteLoop quote fuel t (acc ++ runeBytes r mb)

/-- Go's code for a `'` literal, after its first quote. -/
def unquoteSingle (quote : UInt8) (s : List UInt8) : Option (List UInt8 × List UInt8) :=
  match s with
  | [] => none
  | c :: rest =>
    if c = quote then some ([], rest)
    else if c = 10 then none
    else match unquoteChar s quote with
      | none => none
      | some (r, mb, t) => match t with
        | c' :: rest' => if c' = quote then some (runeBytes r mb, rest') else none
        | [] => none

/-- Go's `unquote(s, true)` on the bytes of `s`: the bytes of the value of the
literal at the start of `s`, and the bytes after it; `none` for
`ErrSyntax`. -/
def unquoteRem (s : List UInt8) : Option (List UInt8 × List UInt8) :=
  match s with
  | [] | [_] => none
  | q :: s' =>
    match breakAt q s' with
    | none => none
    | some (inner, rem) =>
      if q = 96 then some (inner.filter (· ≠ 13), rem)
      else if q = 34 ∨ q = 39 then
        if !(inner.contains 92) && !(inner.contains 10) && fastValid q inner then some (inner, rem)
        else if q = 34 then unquoteLoop q (s'.length + 1) s' [] else unquoteSingle q s'
      else none

/-- Go `strconv.Unquote(s)` on the bytes of `s`: the bytes of the value, or
`none` for `ErrSyntax`, also when bytes follow the literal. -/
def unquote (s : List UInt8) : Option (List UInt8) :=
  match unquoteRem s with
  | some (out, []) => some out
  | _ => none

/-- Go `strconv.QuotedPrefix(s)` on the bytes of `s`: the literal at the start
of `s`, with its quotes, or `none` for `ErrSyntax`. -/
def quotedPrefix (s : List UInt8) : Option (List UInt8) :=
  (unquoteRem s).map fun p => s.take (s.length - p.2.length)

/-- A backquoted literal with no backquote and no carriage return inside is
its text. -/
theorem unquote_raw (t : List UInt8) (h1 : (96 : UInt8) ∉ t) (h2 : (13 : UInt8) ∉ t) :
    unquote (96 :: (t ++ [96])) = some t := by
  have hb := breakAt_append 96 t [] h1
  cases t with
  | nil => simp [unquote, unquoteRem, breakAt]
  | cons c cs =>
    simp only [List.cons_append] at hb ⊢
    simp only [unquote, unquoteRem, hb, ↓reduceIte, Option.some.injEq]
    rw [List.filter_eq_self]
    intro x hx
    have : x ≠ 13 := fun e => h2 (e ▸ hx)
    simpa using this

/-- A double-quoted ASCII literal with no quote, backslash or newline inside
is its text. -/
theorem unquote_ascii (t : List UInt8) (h1 : (34 : UInt8) ∉ t) (h2 : (92 : UInt8) ∉ t)
    (h3 : (10 : UInt8) ∉ t) (h4 : ∀ x ∈ t, x.toNat < 128) :
    unquote (34 :: (t ++ [34])) = some t := by
  have hb := breakAt_append 34 t [] h1
  have hv : fastValid 34 t = true := by simp [fastValid, validUtf8_ascii t h4]
  have hc2 : t.contains 92 = false := by simpa using h2
  have hc3 : t.contains 10 = false := by simpa using h3
  cases t with
  | nil => simp [unquote, unquoteRem, breakAt, hv]
  | cons c cs =>
    simp only [List.cons_append] at hb ⊢
    simp only [unquote, unquoteRem, hb, hc2, hc3, hv, Bool.not_false, Bool.and_self, ↓reduceIte]
    simp

/-! ## CanBackquote -/

/-- Go `strconv.CanBackquote(s)`: no rune that is not valid, no control
character but tab, no backquote, no DEL and no byte order mark. -/
def canBackquote (b : Array UInt8) : Bool :=
  (GoString.runesFrom b 0).all fun p =>
    let d := GoString.decodeAt b p.1
    if 1 < d.2 then d.1 != 0xFEFF
    else d.1 != 0xFFFD && !((d.1.toInt < 32 && d.1 != 9) || d.1 == 96 || d.1 == 127)

/-- Each ASCII byte of a string that can be backquoted is printable or a tab,
and not a backquote. -/
theorem canBackquote_byte (b : Array UInt8) (h : canBackquote b = true) (j : Nat) (hj : j < b.size)
    (ha : b[j].toNat < 128) :
    b[j] ≠ 96 ∧ b[j] ≠ 127 ∧ (32 ≤ b[j].toNat ∨ b[j] = 9) := by
  simp only [canBackquote, List.all_eq_true] at h
  have hm := GoString.mem_runesFrom_ascii b 0 j (Nat.zero_le _) hj ha
  have := h _ hm
  simp only [GoString.decodeAt_ascii b j hj ha] at this
  have hlt : ¬ (1 < 1) := by omega
  simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
  obtain ⟨_, ⟨h1, h2⟩, h3⟩ := this
  have ej : (Int32.ofNat b[j].toNat).toInt = b[j].toNat := by
    rw [Int32.toInt_ofNat_of_lt (by omega)]
  refine ⟨fun e96 => h2 (by rw [e96]; rfl), fun e127 => h3 (by rw [e127]; rfl), ?_⟩
  by_cases h32 : 32 ≤ b[j].toNat
  · exact Or.inl h32
  · right
    have hn : ¬ ((Int32.ofNat b[j].toNat).toInt < 32 ∧ Int32.ofNat b[j].toNat ≠ 9) := by
      simpa [Bool.and_eq_true] using h1
    have h9 : Int32.ofNat b[j].toNat = 9 :=
      Classical.byContradiction fun hne => hn ⟨by omega, hne⟩
    have : (Int32.ofNat b[j].toNat).toInt = 9 := by rw [h9]; rfl
    apply UInt8.toNat_inj.1
    simp only [UInt8.reduceToNat]
    omega

end Strconv

namespace Std

/-- Go `strconv.Unquote(s)`.
[Go 1.27.4, quote.go:379–385](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L379-L385).
Status: exact. -/
def strconvUnquote (s : GoString) : GoM (GoString × Option Err) :=
  pure (match Strconv.unquote s.data.toList with
    | some o => (GoString.ofBytes o, none)
    | none => (GoString.ofBytes [], Strconv.errSyntax))

/-- Exact parser contract, including the rejection of trailing input. As in
GoString.ofBytes, the decoded byte equality requires a representable size.
The registered spec below keeps the projections used by textmore proofs. -/
theorem strconvUnquote_exact (s : GoString) :
    ⦃ True ⦄ strconvUnquote s
    ⦃ fun r => match Strconv.unquoteRem s.data.toList with
        | some (out, []) => r = (GoString.ofBytes out, none) ∧
            (out.length < 2 ^ 63 → r.1.data.toList = out)
        | _ => r = (GoString.ofBytes [], Strconv.errSyntax) ⦄ := by
  refine triple_pure ?_
  unfold Strconv.unquote
  cases Strconv.unquoteRem s.data.toList with
  | none => rfl
  | some p =>
    obtain ⟨out, rest⟩ := p
    cases rest with
    | nil => exact ⟨rfl, fun h => GoString.ofBytes_data h⟩
    | cons => rfl

/-- `strconv.Unquote`: the value of the literal, or `ErrSyntax` and "". -/
@[spec] theorem strconvUnquote_spec (s : GoString) :
    ⦃ True ⦄ strconvUnquote s
    ⦃ fun r => (r.2 = none ∨ r.2 = Strconv.errSyntax) ∧ (r.2 ≠ none → r.1.data.size = 0) ∧
        (∀ t : List UInt8, s.data.toList = 96 :: (t ++ [96]) → (96 : UInt8) ∉ t → (13 : UInt8) ∉ t →
          r.2 = none ∧ r.1.data.toList = t) ∧
        (∀ t : List UInt8, s.data.toList = 34 :: (t ++ [34]) → (34 : UInt8) ∉ t → (92 : UInt8) ∉ t →
          (10 : UInt8) ∉ t → (∀ x ∈ t, x.toNat < 128) → r.2 = none ∧ r.1.data.toList = t) ⦄ := by
  have hs := s.size_lt
  have hlen : ∀ t : List UInt8, s.data.toList = 96 :: (t ++ [96]) ∨ s.data.toList = 34 :: (t ++ [34]) →
      t.length < 2 ^ 63 := by
    intro t ht
    have : s.data.toList.length = s.data.size := by simp
    rcases ht with ht | ht <;> rw [ht] at this <;> simp at this <;> omega
  refine triple_pure ⟨?_, ?_, ?_, ?_⟩
  · split <;> simp
  · split
    · simp
    · intro; simp [GoString.ofBytes]
  · intro t ht h1 h2
    simp only [ht, Strconv.unquote_raw t h1 h2]
    exact ⟨trivial, GoString.ofBytes_data (hlen t (Or.inl ht))⟩
  · intro t ht h1 h2 h3 h4
    simp only [ht, Strconv.unquote_ascii t h1 h2 h3 h4]
    exact ⟨trivial, GoString.ofBytes_data (hlen t (Or.inr ht))⟩

/-- Go `strconv.UnquoteChar(s, quote)`.
[Go 1.27.4, quote.go:255–364](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L255-L364).
Status: exact. -/
def strconvUnquoteChar (s : GoString) (quote : UInt8) : GoM (Int32 × Bool × GoString × Option Err) :=
  pure (match Strconv.unquoteChar s.data.toList quote with
    | some (r, mb, t) => (r, mb, GoString.ofBytes t, none)
    | none => (0, false, GoString.ofBytes [], Strconv.errSyntax))

/-- Full decoded rune, multibyte flag, unconsumed bytes and syntax error.
The registered spec below provides the progress disjunction for loops. -/
theorem strconvUnquoteChar_exact (s : GoString) (quote : UInt8) :
    ⦃ True ⦄ strconvUnquoteChar s quote
    ⦃ fun r => match Strconv.unquoteChar s.data.toList quote with
        | some (v, mb, t) =>
          r.1 = v ∧ r.2.1 = mb ∧ r.2.2.1.data.toList = t ∧ r.2.2.2 = none
        | none => r = (0, false, GoString.ofBytes [], Strconv.errSyntax) ⦄ := by
  refine triple_pure ?_
  cases h : Strconv.unquoteChar s.data.toList quote with
  | none => rfl
  | some p =>
    obtain ⟨v, mb, t⟩ := p
    have ht := Strconv.unquoteChar_tail _ _ _ _ _ h
    rw [Array.length_toList] at ht
    exact ⟨rfl, rfl, GoString.ofBytes_data (Nat.lt_trans ht s.size_lt), rfl⟩

/-- `strconv.UnquoteChar`: the tail is shorter than `s`; an error gives 0,
false, "" and `ErrSyntax`. -/
@[spec] theorem strconvUnquoteChar_spec (s : GoString) (quote : UInt8) :
    ⦃ True ⦄ strconvUnquoteChar s quote
    ⦃ fun r => (r.2.2.2 = none ∧ r.2.2.1.data.size < s.data.size) ∨
        r = (0, false, GoString.ofBytes [], Strconv.errSyntax) ⦄ := by
  have hs := s.size_lt
  refine triple_pure ?_
  split
  · rename_i r mb t h
    left
    have := Strconv.unquoteChar_tail _ _ _ _ _ h
    have hl : s.data.toList.length = s.data.size := by simp
    have ht : t.length < 2 ^ 63 := by omega
    refine ⟨rfl, ?_⟩
    show (GoString.ofBytes t).data.size < s.data.size
    have := GoString.ofBytes_data ht
    have e : (GoString.ofBytes t).data.size = t.length := by
      rw [← Array.length_toList, this]
    omega
  · right; rfl

/-- Go `strconv.CanBackquote(s)`.
[Go 1.27.4, quote.go:208–226](https://github.com/golang/go/blob/go1.27.4/src/strconv/quote.go#L208-L226).
Status: exact. -/
def strconvCanBackquote (s : GoString) : GoM Bool := pure (Strconv.canBackquote s.data)

/-- `strconv.CanBackquote`: if true, each ASCII byte is printable or a tab,
and not a backquote. -/
@[spec] theorem strconvCanBackquote_spec (s : GoString) :
    ⦃ True ⦄ strconvCanBackquote s
    ⦃ fun r => r = Strconv.canBackquote s.data ∧
        (r = true → ∀ j (hj : j < s.data.size), s.data[j].toNat < 128 →
          s.data[j] ≠ 96 ∧ s.data[j] ≠ 127 ∧ (32 ≤ s.data[j].toNat ∨ s.data[j] = 9)) ⦄ :=
  triple_pure ⟨rfl, fun h j hj ha => Strconv.canBackquote_byte s.data h j hj ha⟩

end Std

end Go2Lean
