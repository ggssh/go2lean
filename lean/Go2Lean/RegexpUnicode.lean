/-
Unicode character classes for Go regexp, using Go 1.27.4 and Unicode 17.
The table includes categories, their long aliases and script names. Go
does not consult unicode.Properties or accept arbitrary script abbreviations.
Earlier Go versions can recognize fewer names and assign different runes.

Go source and data are under std/unicode/LICENSE. Regenerate the tables
with Go 1.27.4 using go test ./std/unicode -run TestRegexpData -update.
-/
import Go2Lean.RegexpUnicodeData

namespace Go2Lean.Re

namespace UnicodeClass

/-- Both stored keys and input use lower case instead of capitalizing the
first letter on both sides. As in Go, only ASCII letters change case.
[Go 1.27.4, regexp/syntax/parse.go:1680–1715](https://github.com/golang/go/blob/go1.27.4/src/regexp/syntax/parse.go#L1680-L1715) -/
def canonical (bs : List UInt8) : String :=
  String.ofList (bs.filterMap fun c =>
    if c == 95 || c == 45 || c == 32 then none
    else some (Char.ofNat (if 65 ≤ c && c ≤ 90 then c.toNat + 32 else c.toNat)))

/-- The generator expands strided ranges into singleton ranges. The upper
endpoint occupies the low 21 bits, enough for every Unicode code point. -/
def unpack (n : Nat) : Nat × Nat := (n / 2097152, n % 2097152)

theorem unpack_eq (lo hi : Nat) (h : hi ≤ 0x10ffff) :
    unpack (lo * 2097152 + hi) = (lo, hi) := by
  unfold unpack
  congr 1 <;> omega

/-- Look up a positive class. Fold tables add every rune outside the class
whose simple fold orbit intersects it. Negation applies to this union.
[Go 1.27.4, regexp/syntax/parse.go:1720–1755](https://github.com/golang/go/blob/go1.27.4/src/regexp/syntax/parse.go#L1720-L1755) -/
def ranges (key : String) (fold : Bool) : Option (List (Nat × Nat)) :=
  if key == "any" then some [(0, 0x10ffff)]
  else if key == "ascii" then
    some (if fold then [(0, 127), (0x17f, 0x17f), (0x212a, 0x212a)] else [(0, 127)])
  else do
    let (_, base, extra) ← RegexpUnicodeData.tables.find? (fun t => t.1 == key)
    return (if fold then base ++ extra else base).toList.map unpack

/-- A leading caret complements the class a second time after `\P`.
Assigned is the complement of Cn. -/
def lookup (name : List UInt8) (negative fold : Bool) : Option (List (Nat × Nat) × Bool) := do
  let caret := name.head? == some 94
  let key := canonical (if caret then name.drop 1 else name)
  let assigned := key == "assigned"
  let rs ← ranges (if assigned then "cn" else key) fold
  return (rs, (negative != caret) != assigned)

/-- Switching between `\p` and `\P` always reverses the polarity, even
for Assigned and names with a leading caret. Unknown names stay unknown. -/
theorem lookup_negate (name : List UInt8) (negative fold : Bool) :
    lookup name (!negative) fold =
      (lookup name negative fold).map (fun (rs, neg) => (rs, !neg)) := by
  unfold lookup
  simp only
  generalize (name.head? == some 94) = caret
  generalize canonical (if caret then List.drop 1 name else name) = key
  generalize (key == "assigned") = assigned
  generalize ranges (if assigned then "cn" else key) fold = result
  cases result <;> cases negative <;> cases caret <;> cases assigned <;> rfl

/-- Consume one rune or a braced name up to the first closing brace.
No known name needs a non-ASCII rune, but the width is needed to
distinguish a valid unknown name from invalid UTF-8. -/
def splitName : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | 123 :: bs =>
    let i := bs.findIdx (· == 125)
    if i < bs.length then some (bs.take i, bs.drop (i+1)) else none
  | c :: bs =>
    if c < 128 then some ([c], bs)
    else
      let n := if c < 224 then 1 else if c < 240 then 2 else 3
      some (c :: bs.take n, bs.drop n)

theorem splitName_shorter (bs name tail : List UInt8) (h : splitName bs = some (name, tail)) :
    tail.length < bs.length := by
  unfold splitName at h
  split at h
  · cases h
  · simp only at h
    split at h
    · cases h
      simp only [List.length_drop, List.length_cons]
      omega
    · cases h
  · split at h
    · cases h; simp
    · cases h
      simp only [List.length_drop, List.length_cons]
      omega

def invalid (name : List UInt8) : List UInt8 :=
  if ByteArray.validateUTF8 ⟨name.toArray⟩ then "invalid character class range".toUTF8.toList
  else "invalid UTF-8".toUTF8.toList

end UnicodeClass

/-- Parse a complete class token beginning with `\p` or `\P`, returning
the ranges, their polarity and the unconsumed bytes. An unrelated token
is left to the other regexp parsers. Unknown names produce syntax errors.
[Go 1.27.4, regexp/syntax/parse.go:1760–1832](https://github.com/golang/go/blob/go1.27.4/src/regexp/syntax/parse.go#L1760-L1832) -/
def parseUnicodeClass (t : List UInt8) (fold : Bool) :
    Except (List UInt8) (Option (List (Nat × Nat) × Bool × List UInt8)) :=
  match t with
  | 92 :: p :: rest =>
    if p != 112 && p != 80 then .ok none
    else
      match UnicodeClass.splitName rest with
      | none => .error (UnicodeClass.invalid rest)
      | some (name, tail) =>
        match UnicodeClass.lookup name (p == 80) fold with
        | none => .error (UnicodeClass.invalid name)
        | some (rs, neg) => .ok (some (rs, neg, tail))
  | _ => .ok none

/-- A successful parse consumes a complete name and returns exactly the
ranges and polarity selected for it, leaving a strictly shorter suffix. -/
theorem parseUnicodeClass_spec (t tail : List UInt8) (fold neg : Bool) (rs : List (Nat × Nat))
    (h : parseUnicodeClass t fold = .ok (some (rs, neg, tail))) :
    tail.length < t.length ∧
      ∃ p rest name, t = 92 :: p :: rest ∧ (p = 112 ∨ p = 80) ∧
        UnicodeClass.splitName rest = some (name, tail) ∧
        UnicodeClass.lookup name (p == 80) fold = some (rs, neg) := by
  unfold parseUnicodeClass at h
  split at h
  · rename_i p rest
    split at h
    · cases h
    · rename_i hp
      split at h
      · cases h
      · rename_i name suffix hsplit
        split at h
        · cases h
        · rename_i _ _ hlookup
          cases h
          have hlen := UnicodeClass.splitName_shorter _ _ _ hsplit
          refine ⟨by simp only [List.length_cons]; omega, p, rest, name, rfl, ?_, hsplit, hlookup⟩
          simp at hp
          by_cases he : p = 112
          · exact Or.inl he
          · exact Or.inr (hp he)
  · cases h

end Go2Lean.Re
