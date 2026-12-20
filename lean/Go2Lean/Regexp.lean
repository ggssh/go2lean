/-
Models of `regexp` (issue #70): `regexp.Compile`, `regexp.MustCompile`,
`regexp.MatchString`, `regexp.QuoteMeta` and the methods `Match`, `MatchString`,
`FindString`, `FindIndex`, `FindStringIndex`, `FindStringSubmatch`, `FindSubmatchIndex`, `FindStringSubmatchIndex`,
`FindAllString`, `FindAllStringSubmatch`, `FindAllIndex`, `FindAllStringIndex`,
`FindAllSubmatchIndex`, `FindAllStringSubmatchIndex`, `Split`, `ReplaceAll`, `ReplaceAllString`, `ReplaceAllLiteral`, `ReplaceAllLiteralString`, `SubexpNames`, `SubexpIndex`, `NumSubexp`
and `String` of a `*regexp.Regexp`.

A `Regexp` is the pattern and its syntax tree (`Re`). The functions are
trusted functions of the pattern and the input: a backtracking matcher that
gives the match that Go gives (the leftmost match, and among the matches at
that place, the first that a backtracking matcher finds, which is the rule of
Go for the syntax of Perl). The differential test compares the model with Go
on many patterns and inputs (`examples/regexps`). The result theorems specify the values
computed from this parser and matcher. Their agreement with Go is tested,
including capture offsets and zero-width matches in the regexpcaptures fixture.

The syntax that the model knows: a literal, `.`, a class `[a-z]` (with a
range, `^`, hex escapes `\x41` and `\x{1F600}`, and the escapes `\d \D \w \W \s \S` and a character), `^`, `$`,
`\A`, `\z`, `\b`, `\B`, a group `(…)`, `(?:…)`, `(?P<name>…)`, `(?<name>…)`,
a choice `|`, and the repetitions `* + ? {n} {n,} {n,m}` with the lazy forms.
Another syntax (flags such as `(?i)`, `\p{L}`, `[[:alpha:]]`, `\Q…\E`)
gives a compile error in the model, which Go may accept; the translator
rejects a constant pattern with such a syntax (see `docs/trust.md`).

The model has a fuel for the matcher: a match that needs more steps than the
fuel (a pattern with nested repetitions on a long text) gives no match. The text
of a compile error has the message of Go and not its fragment.

| Go | Model |
|---|---|
| `regexp.Compile(p)`, `regexp.MustCompile(p)` | `Std.regexpCompile`, `Std.regexpMustCompile` |
| `regexp.MatchString(p, s)`, `regexp.QuoteMeta(s)` | `Std.regexpMatchStringPat`, `Std.regexpQuoteMeta` |
| `re.Match(b)` | `Std.regexpMatch` |
| `re.MatchString(s)`, `re.FindString(s)` | `Std.regexpMatchString`, `Std.regexpFindString` |
| `re.FindIndex(b)`, `re.FindSubmatchIndex(b)` | `Std.regexpFindIndex`, `Std.regexpFindSubmatchIndex` |
| `re.FindStringIndex(s)`, `re.FindStringSubmatchIndex(s)` | `Std.regexpFindStringIndex`, `Std.regexpFindStringSubmatchIndex` |
| `re.FindStringSubmatch(s)`, `re.FindAllString(s, n)` | `Std.regexpFindStringSubmatch`, `Std.regexpFindAllString` |
| `re.FindAllStringSubmatch(s, n)` | `Std.regexpFindAllStringSubmatch` |
| `re.ReplaceAll(b, repl)`, `re.ReplaceAllLiteral(b, repl)` | `Std.regexpReplaceAll`, `Std.regexpReplaceAllLiteral` |
| `re.ReplaceAllString(s, r)`, `re.ReplaceAllLiteralString(s, r)` | `Std.regexpReplaceAllString`, `Std.regexpReplaceAllLiteralString` |
| `re.FindAllIndex(b, n)`, `re.FindAllStringIndex(s, n)` | `Std.regexpFindAllIndex`, `Std.regexpFindAllStringIndex` |
| `re.FindAllSubmatchIndex(b, n)`, `re.FindAllStringSubmatchIndex(s, n)` | `Std.regexpFindAllSubmatchIndex`, `Std.regexpFindAllStringSubmatchIndex` |
| `re.Split(s, n)` | `Std.regexpSplit` |
| `re.SubexpNames()`, `re.SubexpIndex(name)` | `Std.regexpSubexpNames`, `Std.regexpSubexpIndex` |
| `re.NumSubexp()`, `re.String()` | `Std.regexpNumSubexp`, `Std.regexpString` |
-/
import Go2Lean.Gen.Unicode
import Go2Lean.Monad
import Go2Lean.Int
import Go2Lean.Str
import Go2Lean.Slice
import Go2Lean.Sub
import Go2Lean.Strings
import Go2Lean.Errors

open Std.WP

namespace Go2Lean

/-- A class of runes: the ranges, the groups that are negated (from `\D`, `\W`
and `\S` in a class), and whether the whole class is negated. -/
structure Cls where
  neg : Bool
  ranges : List (Nat × Nat)
  nots : List (List (Nat × Nat))
  deriving DecidableEq

/-- The syntax tree of a regular expression. -/
inductive Re where
  | empty
  | char (r : Nat)
  | any
  | cls (c : Cls)
  | bot
  | eot
  | wordB
  | notWordB
  | cat (a b : Re)
  | alt (a b : Re)
  | group (n : Nat) (r : Re)
  | star (greedy : Bool) (r : Re)
  | plus (greedy : Bool) (r : Re)
  /-- A later iteration of `plus`: the parser does not make it. An iteration that matches the empty text ends the thread, as in Go. -/
  | plusIter (greedy : Bool) (r : Re)
  | quest (greedy : Bool) (r : Re)
  deriving DecidableEq, Inhabited

/-- A `*regexp.Regexp`: the pattern, its tree, the number of groups and their names.
[Go 1.24.11, src/regexp/regexp.go:80–100](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L80-L100).
Status: assumption (supported patterns up to 1000 bytes). -/
structure Regexp where
  src : GoString
  prog : Re
  ncap : Nat
  names : List (Nat × List UInt8)
  ncap_lt : ncap < 2 ^ 61
  deriving DecidableEq

instance : Inhabited Regexp := ⟨⟨default, .empty, 0, [], by decide⟩⟩

instance : GoShow Regexp := ⟨fun _ => "{}"⟩

namespace Re

abbrev B := List UInt8
abbrev Caps := Array (Option Nat)

def byte (c : Char) : UInt8 := c.toNat.toUInt8
def msg (s : String) : B := s.toUTF8.toList

def inRanges (rs : List (Nat × Nat)) (r : Nat) : Bool := rs.any fun (lo, hi) => lo ≤ r && r ≤ hi

def clsHas (c : Cls) (r : Nat) : Bool :=
  (inRanges c.ranges r || c.nots.any fun g => !inRanges g r) != c.neg

def isWordByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95

def wordAt (inp : Array UInt8) (i : Nat) : Bool := i < inp.size && isWordByte inp[i]!
def wordBefore (inp : Array UInt8) (i : Nat) : Bool := 0 < i && isWordByte inp[i - 1]!

def runeAt (inp : Array UInt8) (i : Nat) : Nat × Nat :=
  let (r, w) := GoString.decodeAt inp i
  (r.toInt.toNat, w)

/-- The number of nodes. -/
def size : Re → Nat
  | .cat a b => a.size + b.size + 1
  | .alt a b => a.size + b.size + 1
  | .group _ r => r.size + 1
  | .star _ r => r.size + 1
  | .plus _ r => r.size + 1
  | .plusIter _ r => r.size + 1
  | .quest _ r => r.size + 1
  | _ => 1

/-- Try the first, and the second if the first gives nothing. -/
def first {α : Type} (a : Option α) (b : Unit → Option α) : Option α :=
  match a with
  | some x => some x
  | none => b ()

/-- The backtracking matcher, with a continuation `k` for the rest of the pattern. The
priority of the alternatives is that of Go. A repetition of something that can
match the empty text does not loop on an empty match, as in Go. -/
def run (inp : Array UInt8) : Nat → Re → Nat → Caps → (Nat → Caps → Option (Nat × Caps)) → Option (Nat × Caps)
  | 0, _, _, _, _ => none
  | fuel + 1, r, i, c, k =>
    match r with
    | .empty => k i c
    | .char x =>
      if i < inp.size then
        let (r', w) := runeAt inp i
        if r' == x then k (i + w) c else none
      else none
    | .any =>
      if i < inp.size then
        let (r', w) := runeAt inp i
        if r' != 10 then k (i + w) c else none
      else none
    | .cls cl =>
      if i < inp.size then
        let (r', w) := runeAt inp i
        if clsHas cl r' then k (i + w) c else none
      else none
    | .bot => if i == 0 then k i c else none
    | .eot => if i == inp.size then k i c else none
    | .wordB => if wordBefore inp i != wordAt inp i then k i c else none
    | .notWordB => if wordBefore inp i == wordAt inp i then k i c else none
    | .cat a b => run inp fuel a i c (fun i' c' => run inp fuel b i' c' k)
    | .alt a b => first (run inp fuel a i c k) (fun _ => run inp fuel b i c k)
    | .group n x =>
      run inp fuel x i (c.set! (2 * n) (some i)) (fun i' c' => k i' (c'.set! (2 * n + 1) (some i')))
    | .quest g x =>
      if g then first (run inp fuel x i c k) (fun _ => k i c)
      else first (k i c) (fun _ => run inp fuel x i c k)
    | .plus g x =>
      run inp fuel x i c fun i' c' =>
        let rep : Unit → Option (Nat × Caps) := fun _ => if i < i' then run inp fuel (.plusIter g x) i' c' k else none
        if g then first (rep ()) (fun _ => k i' c') else first (k i' c') rep
    | .plusIter g x =>
      run inp fuel x i c fun i' c' =>
        if i' == i then none
        else
          let rep : Unit → Option (Nat × Caps) := fun _ => run inp fuel (.plusIter g x) i' c' k
          if g then first (rep ()) (fun _ => k i' c') else first (k i' c') rep
    | .star g x =>
      if g then first (run inp fuel (.plus g x) i c k) (fun _ => k i c)
      else first (k i c) (fun _ => run inp fuel (.plus g x) i c k)

/-- The leftmost match that starts at `start` or later: the groups as byte positions. -/
def search (re : Regexp) (inp : Array UInt8) (start : Nat) : Option Caps :=
  let fuel := 200 * (inp.size + 2) * (re.prog.size + 1) + 10000
  let caps0 : Caps := Array.replicate (2 * (re.ncap + 1)) none
  let rec go : Nat → Nat → Option Caps
    | 0, _ => none
    | n + 1, s =>
      if inp.size < s then none
      else
        match run inp fuel re.prog s caps0 (fun e c => some (e, c)) with
        | some (e, c) => some ((c.set! 0 (some s)).set! 1 (some e))
        | none => if s < inp.size then go n (s + (runeAt inp s).2) else none
  go (inp.size + 2) start

/-- The start and the end of a group. -/
def span (c : Caps) (n : Nat) : Option (Nat × Nat) :=
  match c[2 * n]?.getD none, c[2 * n + 1]?.getD none with
  | some a, some b => some (a, b)
  | _, _ => none

def sub (inp : Array UInt8) (a b : Nat) : GoString := GoString.ofBytes (inp.extract a b).toList

/-- The matches of `FindAll`: the rules of Go for empty matches. -/
def allMatches (re : Regexp) (inp : Array UInt8) (limit : Nat) : List Caps :=
  let rec go : Nat → Nat → Option Nat → Nat → List Caps
    | 0, _, _, _ => []
    | fuel + 1, pos, prevEnd, count =>
      if limit ≤ count || inp.size < pos then []
      else
        match search re inp pos with
        | none => []
        | some c =>
          let s := (span c 0).getD (0, 0)
          let (accept, pos') :=
            if s.2 == pos then
              (some s.1 != prevEnd, if pos < inp.size then pos + (runeAt inp pos).2 else inp.size + 1)
            else (true, s.2)
          if accept then c :: go fuel pos' (some s.2) (count + 1) else go fuel pos' (some s.2) count
  go (inp.size + 3) 0 none 0

def isNameByte (b : UInt8) : Bool := isWordByte b

/-- Capture declarations are ASCII, but replacement references consume
Unicode letters and decimal digits as well as underscores. -/
def referenceLength (t : Array UInt8) : Nat :=
  let rec scan : Nat → Nat → Nat
    | 0, i => i
    | fuel + 1, i =>
      if h : i < t.size then
        if t[i] < 128 then
          if isNameByte t[i] then scan fuel (i + 1) else i
        else
          let (r, width) := GoString.decodeAt t i
          if (Unicode.IsLetter r).toOption == some true || (Unicode.IsDigit r).toOption == some true then
            scan fuel (i + width)
          else i
      else i
  scan t.size 0

/-- Go `extract`: a name or number after `$`, and the rest. -/
def extract (t : B) : Option (B × Int × B) :=
  if t.isEmpty then none
  else
    let brace := t.head? == some (byte '{')
    let t1 := if brace then t.drop 1 else t
    let name := t1.take (referenceLength t1.toArray)
    if name.isEmpty then none
    else
      let after := t1.drop name.length
      if brace && after.head? != some (byte '}') then none
      else
        let rest := if brace then after.drop 1 else after
        let digits := name.all fun b => 48 ≤ b && b ≤ 57
        let num : Int :=
          if !digits || name.length > 9 then -1
          else if name.head? == some (byte '0') && name.length > 1 then -1
          else name.foldl (fun n b => n * 10 + (b.toNat - 48 : Nat)) 0
        some (name, num, rest)

/-- Go `re.expand`: the template with `$1`, `${name}` and `$$`. -/
def expand (re : Regexp) (inp : Array UInt8) (c : Caps) : Nat → B → B
  | 0, t => t
  | fuel + 1, t =>
    match t.findIdx? (· == byte '$') with
    | none => t
    | some i =>
      let before := t.take i
      let t1 := t.drop (i + 1)
      if t1.head? == some (byte '$') then before ++ [byte '$'] ++ expand re inp c fuel (t1.drop 1)
      else
        match extract t1 with
        | none => before ++ [byte '$'] ++ expand re inp c fuel t1
        | some (name, num, rest) =>
          let v : B :=
            if 0 ≤ num then
              match span c num.toNat with
              | some (a, b) => (inp.extract a b).toList
              | none => []
            else
              -- The first group with the name that took part in the match: two groups can have one name.
              match (re.names.filter (fun p => p.2 == name)).findSome? (fun p => span c p.1) with
              | some (a, b) => (inp.extract a b).toList
              | none => []
          before ++ v ++ expand re inp c fuel rest

/-- Go `re.replaceAll`: the replacement text for a match is `repl`. -/
def replaceAll (re : Regexp) (inp : Array UInt8) (repl : Caps → B) : B :=
  let rec go : Nat → Nat → Nat → B
    | 0, lastEnd, _ => (inp.extract lastEnd inp.size).toList
    | fuel + 1, lastEnd, searchPos =>
      if inp.size < searchPos then (inp.extract lastEnd inp.size).toList
      else
        match search re inp searchPos with
        | none => (inp.extract lastEnd inp.size).toList
        | some c =>
          let (a0, a1) := (span c 0).getD (0, 0)
          let copied := (inp.extract lastEnd a0).toList
          let r := if lastEnd < a1 || a0 == 0 then repl c else []
          let width := if searchPos < inp.size then (runeAt inp searchPos).2 else 0
          let pos' :=
            if a1 < searchPos + width then searchPos + width
            else if a1 < searchPos + 1 then searchPos + 1
            else a1
          copied ++ r ++ go fuel a1 pos'
  go (inp.size + 3) 0 0


/-- A reference consumes part of the template, never adding more text to scan. -/
theorem extract_rest {t name rest : B} {n : Int} (h : extract t = some (name, n, rest)) :
    rest.length ≤ t.length := by
  unfold extract at h
  split at h
  · contradiction
  dsimp only at h
  cases hb : (t.head? == some (byte '{')) <;>
    simp only [hb, Bool.false_eq_true, Bool.false_and, Bool.true_and, ite_true, ite_false] at h
  all_goals
    repeat first | contradiction | split at h
  all_goals
    have := congrArg (fun p : B × Int × B => p.2.2.length) (Option.some.inj h)
    simp only [List.length_drop] at this
    omega

/-- One recursive expansion copies at most one source span and one prefix
of the template. The fuel is the initial template length plus one. -/
theorem expand_length (r : Regexp) (src : Array UInt8) (c : Caps) (fuel : Nat) (t : B) :
    (expand r src c fuel t).length ≤ (fuel + 1) * (src.size + t.length + 1) := by
  induction fuel generalizing t with
  | zero => simp [expand]; omega
  | succ fuel ih =>
    have recBound (u : B) (hu : u.length ≤ t.length) :
        (expand r src c fuel u).length ≤ (fuel + 1) * (src.size + t.length + 1) :=
      Nat.le_trans (ih u) (Nat.mul_le_mul_left _ (by omega))
    rw [expand, Nat.succ_mul]
    split
    · omega
    · rename_i i _
      dsimp only
      split
      · have := recBound ((t.drop (i+1)).drop 1) (by simp)
        simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
        omega
      · split
        · have := recBound (t.drop (i+1)) (by simp)
          simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
          omega
        · rename_i name num rest he
          have hr := recBound rest (Nat.le_trans (extract_rest he) (by simp))
          simp only [List.length_append, List.length_take]
          split <;> split <;> simp only [Array.length_toList, Array.size_extract, List.length_nil] <;> omega

/-- Bound the unmatched prefix and replacement for every iteration,
including empty matches, plus the last suffix. -/
theorem replaceAll_length (r : Regexp) (src : Array UInt8) (f : Caps → B) (m : Nat)
    (h : ∀ c, (f c).length ≤ m) :
    (replaceAll r src f).length ≤ (src.size + 3) * (src.size + m) + src.size := by
  suffices bound : ∀ fuel last pos, (replaceAll.go r src f fuel last pos).length ≤
      fuel * (src.size + m) + src.size from bound _ _ _
  intro fuel
  induction fuel with
  | zero => intros; simp [replaceAll.go]
  | succ fuel ih =>
    intro last pos
    rw [replaceAll.go, Nat.succ_mul]
    split
    · simp; omega
    · split
      · simp; omega
      · rename_i c _
        cases hp : (span c 0).getD (0, 0) with
        | mk a b =>
          simp only [List.length_append, Array.length_toList, Array.size_extract]
          generalize (if b < _ then _ else _) = next
          have := ih b next
          have := h c
          split <;> first | omega | (simp only [List.length_nil]; omega)

/-! ## The parser -/

/-- The state of the parser: the rest of the pattern, the number of groups and their names. -/
structure PS where
  rest : B
  ncap : Nat
  names : List (Nat × B)

def isDigitB (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def isAlnumB (b : UInt8) : Bool := isDigitB b || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)

/-- `\d`, `\s` and `\w` and the negated forms: the ranges, and whether they are negated. -/
def perlClass (c : UInt8) : Option (List (Nat × Nat) × Bool) :=
  if c == byte 'd' then some ([(48, 57)], false)
  else if c == byte 'D' then some ([(48, 57)], true)
  else if c == byte 's' then some ([(9, 10), (12, 13), (32, 32)], false)
  else if c == byte 'S' then some ([(9, 10), (12, 13), (32, 32)], true)
  else if c == byte 'w' then some ([(48, 57), (65, 90), (95, 95), (97, 122)], false)
  else if c == byte 'W' then some ([(48, 57), (65, 90), (95, 95), (97, 122)], true)
  else none

/-- The rune of a single-character escape. -/
def escapeRune (c : UInt8) : Option Nat :=
  if c < 128 && !isAlnumB c then some c.toNat
  else if c == byte 'a' then some 7
  else if c == byte 'f' then some 12
  else if c == byte 'n' then some 10
  else if c == byte 'r' then some 13
  else if c == byte 't' then some 9
  else if c == byte 'v' then some 11
  else none

def isOctB (b : UInt8) : Bool := 48 ≤ b && b ≤ 55

/-- Go regexp/syntax accepts exactly two digits or a nonempty braced
sequence. The value denotes a rune even for a two-digit escape. -/
def hexDigit (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else none

def hexValue : B → Nat → Option Nat
  | [], a => if a ≤ 0x10ffff then some a else none
  | c :: cs, a => do
    let next := a * 16 + (← hexDigit c)
    if next ≤ 0x10ffff then hexValue cs next else none

theorem hexValue_bound (ds : B) (a n : Nat) (h : hexValue ds a = some n) :
    n ≤ 0x10ffff := by
  induction ds generalizing a with
  | nil => unfold hexValue at h; split at h <;> simp_all
  | cons c cs ih =>
    cases hd : hexDigit c with
    | none => simp [hexValue, hd] at h
    | some d =>
      by_cases hb : a * 16 + d ≤ 0x10ffff
      · exact ih (a * 16 + d) (by simpa [hexValue, hd, hb] using h)
      · simp [hexValue, hd, hb] at h

def hexEscape (t : B) : Option (Nat × B) := do
  let (ds, rest) ← match t with
    | 123 :: tail =>
      let ds := tail.takeWhile (fun c => c != 125)
      if ds.isEmpty || ds.length == tail.length then none
      else some (ds, tail.drop (ds.length + 1))
    | a :: b :: rest => some ([a, b], rest)
    | _ => none
  return (← hexValue ds 0, rest)

/-- An escape, after its `\`: the rune and the rest. The octal escapes are those of
Go: `\0` with up to two more octal digits, and `\1` to `\7` with one or two more
(a single digit from 1 to 7 would be a back reference, which Go does not have). -/
def escapeAt (e : UInt8) (r : B) : Option (Nat × B) :=
  if e == byte 'x' then hexEscape r
  else if isOctB e then
    if e != byte '0' && !(match r with | d :: _ => isOctB d | [] => false) then none
    else
      let ds := (r.take 2).takeWhile isOctB
      some (ds.foldl (fun n d => n * 8 + (d.toNat - 48)) (e.toNat - 48), r.drop ds.length)
  else (escapeRune e).map (·, r)

/-- A character of the pattern that is not an escape: the rune and the rest. -/
def literalRune (t : B) : Except B (Nat × B) :=
  match t with
  | [] => .error (msg "unexpected end")
  | _ =>
    let arr := t.toArray
    let (r, w) := runeAt arr 0
    if r == 0xFFFD && w == 1 then .error (msg "invalid UTF-8") else .ok (r, t.drop w)

/-- `parseInt` of Go: a number without a leading zero, or -1 if it is too large. -/
def parseInt (t : B) : Option (Int × B) :=
  let ds := t.takeWhile isDigitB
  if ds.isEmpty then none
  else if ds.length > 1 && ds.head? == some 48 then none
  else
    let v : Int := ds.foldl (fun n b => if n < 0 || n ≥ 100000000 then -1 else n * 10 + (b.toNat - 48 : Nat)) 0
    some (v, t.drop ds.length)

/-- `{n}`, `{n,}` and `{n,m}` at the start of `t`: the bounds (-1 for no maximum) and the rest. -/
def parseBrace (t : B) : Option (Int × Int × B) :=
  match t with
  | c :: s =>
    if c != byte '{' then none
    else
      match parseInt s with
      | none => none
      | some (mn, s1) =>
        match s1 with
        | [] => none
        | d :: s2 =>
          if d == byte '}' then some (mn, mn, s2)
          else if d != byte ',' then none
          else
            match s2 with
            | [] => none
            | e :: s3 =>
              if e == byte '}' then some (mn, -1, s3)
              else
                match parseInt s2 with
                | none => none
                | some (mx, s4) =>
                  match s4 with
                  | f :: s5 => if f == byte '}' then some ((if mx < 0 then -1 else mn), mx, s5) else none
                  | [] => none
  | [] => none

def repN (x : Re) : Nat → Re
  | 0 => .empty
  | 1 => x
  | n + 2 => .cat x (repN x (n + 1))

def nestedQuest (g : Bool) (x : Re) : Nat → Re
  | 0 => .empty
  | k + 1 => .quest g (.cat x (nestedQuest g x k))

/-- The expansion of `x{mn,mx}` (Go `simplify`). -/
def applyBrace (g : Bool) (x : Re) (mn mx : Nat) (unbounded : Bool) : Re :=
  if unbounded then
    if mn == 0 then .star g x else if mn == 1 then .plus g x else .cat (repN x (mn - 1)) (.plus g x)
  else if mn == mx then repN x mn
  else .cat (repN x mn) (nestedQuest g x (mx - mn))

def catAll : List Re → Re
  | [] => .empty
  | [x] => x
  | x :: xs => .cat x (catAll xs)

/-- A single class item: a character, or a range `a-z`, after a `[`; the rest. -/
def classChar (t : B) : Except B (Nat × B) :=
  match t with
  | c :: r =>
    if c == byte '\\' then
      match r with
      | [] => .error (msg "trailing backslash at end of expression")
      | e :: r' =>
        match escapeAt e r' with
        | some (v, r'') => .ok (v, r'')
        | none => .error (msg "invalid escape sequence")
    else literalRune t
  | [] => .error (msg "missing closing ]")

/-- The class after `[`: the class and the rest. -/
def parseClass (fuel : Nat) (t0 : B) : Except B (Re × B) :=
  let (neg, t1) := if t0.head? == some (byte '^') then (true, t0.drop 1) else (false, t0)
  let rec go : Nat → Bool → B → List (Nat × Nat) → List (List (Nat × Nat)) → Except B (Re × B)
    | 0, _, _, _, _ => .error (msg "class too long")
    | f + 1, first, t, rs, ns =>
      match t with
      | [] => .error (msg "missing closing ]")
      | c :: rest =>
        if c == byte ']' && !first then .ok (.cls ⟨neg, rs, ns⟩, rest)
        else if c == byte '[' && rest.head? == some (byte ':') then .error (msg "unsupported: character class name")
        else
          let perl : Option (List (Nat × Nat) × Bool) :=
            if c == byte '\\' then (match rest with | e :: _ => perlClass e | [] => none) else none
          match perl with
          | some (rg, isNeg) =>
            if isNeg then go f false (rest.drop 1) rs (rg :: ns) else go f false (rest.drop 1) (rg ++ rs) ns
          | none =>
            if c == byte '\\' && (match rest with | e :: _ => e == byte 'p' || e == byte 'P' || e == byte 'Q' | [] => false) then
              .error (msg "unsupported: escape")
            else
              match classChar t with
              | .error e => .error e
              | .ok (lo, t2) =>
                if t2.head? == some (byte '-') && t2.length ≥ 2 && t2[1]! != byte ']' then
                  match classChar (t2.drop 1) with
                  | .error e => .error e
                  | .ok (hi, t3) =>
                    if hi < lo then .error (msg "invalid character class range") else go f false t3 ((lo, hi) :: rs) ns
                else go f false t2 ((lo, lo) :: rs) ns
  go (t1.length + 2) true t1 [] []

def isRepeatAt (t : B) : Bool :=
  match t with
  | c :: _ => c == byte '*' || c == byte '+' || c == byte '?' || (parseBrace t).isSome
  | [] => false

/-- A repetition operator after an item. -/
def parseRepeat (x : Re) (ps : PS) : Except B (Re × PS) :=
  match ps.rest with
  | c :: r =>
    let simple : Option (Bool → Re) :=
      if c == byte '*' then some (fun g => .star g x)
      else if c == byte '+' then some (fun g => .plus g x)
      else if c == byte '?' then some (fun g => .quest g x)
      else none
    match simple with
    | some mk =>
      let (g, r') := if r.head? == some (byte '?') then (false, r.drop 1) else (true, r)
      if isRepeatAt r' then .error (msg "invalid nested repetition operator")
      else .ok (mk g, { ps with rest := r' })
    | none =>
      match parseBrace ps.rest with
      | none => .ok (x, ps)
      | some (mn, mx, r') =>
        if mn < 0 || mn > 1000 || mx > 1000 || (0 ≤ mx && mn > mx) then .error (msg "invalid repeat count")
        else
          let (g, r'') := if r'.head? == some (byte '?') then (false, r'.drop 1) else (true, r')
          if isRepeatAt r'' then .error (msg "invalid nested repetition operator")
          else .ok (applyBrace g x mn.toNat (if mx < 0 then 0 else mx.toNat) (mx < 0), { ps with rest := r'' })
  | [] => .ok (x, ps)

mutual
/-- An alternation: the choices up to a `)` or the end. -/
def parseAlt : Nat → PS → Except B (Re × PS)
  | 0, _ => .error (msg "expression too nested")
  | f + 1, ps =>
    match parseConcat f ps [] with
    | .error e => .error e
    | .ok (a, ps1) =>
      if ps1.rest.head? == some (byte '|') then
        match parseAlt f { ps1 with rest := ps1.rest.drop 1 } with
        | .error e => .error e
        | .ok (b, ps2) => .ok (.alt a b, ps2)
      else .ok (a, ps1)

/-- A sequence of items (in `acc`, last first). -/
def parseConcat : Nat → PS → List Re → Except B (Re × PS)
  | 0, _, _ => .error (msg "expression too long")
  | f + 1, ps, acc =>
    match ps.rest with
    | [] => .ok (catAll acc.reverse, ps)
    | c :: _ =>
      if c == byte '|' || c == byte ')' then .ok (catAll acc.reverse, ps)
      else
        match parseAtom f ps with
        | .error e => .error e
        | .ok (x, ps1) =>
          match parseRepeat x ps1 with
          | .error e => .error e
          | .ok (y, ps2) => parseConcat f ps2 (y :: acc)

/-- One item. -/
def parseAtom : Nat → PS → Except B (Re × PS)
  | 0, _ => .error (msg "expression too long")
  | f + 1, ps =>
    match ps.rest with
    | [] => .error (msg "unexpected end")
    | c :: r =>
      if c == byte '(' then parseGroup f { ps with rest := r }
      else if c == byte '[' then
        match parseClass (r.length + 2) r with
        | .error e => .error e
        | .ok (x, r') => .ok (x, { ps with rest := r' })
      else if c == byte '.' then .ok (.any, { ps with rest := r })
      else if c == byte '^' then .ok (.bot, { ps with rest := r })
      else if c == byte '$' then .ok (.eot, { ps with rest := r })
      else if c == byte '\\' then
        match r with
        | [] => .error (msg "trailing backslash at end of expression")
        | e :: r' =>
          match perlClass e with
          | some (rg, isNeg) => .ok (.cls ⟨isNeg, rg, []⟩, { ps with rest := r' })
          | none =>
            if e == byte 'b' then .ok (.wordB, { ps with rest := r' })
            else if e == byte 'B' then .ok (.notWordB, { ps with rest := r' })
            else if e == byte 'A' then .ok (.bot, { ps with rest := r' })
            else if e == byte 'z' then .ok (.eot, { ps with rest := r' })
            else if e == byte 'p' || e == byte 'P' || e == byte 'Q' || e == byte 'C' then
              .error (msg "unsupported: escape")
            else
              match escapeAt e r' with
              | some (v, r'') => .ok (.char v, { ps with rest := r'' })
              | none => .error (msg "invalid escape sequence")
      else if c == byte '*' || c == byte '+' || c == byte '?' then .error (msg "missing argument to repetition operator")
      else if (parseBrace ps.rest).isSome then .error (msg "missing argument to repetition operator")
      else
        match literalRune ps.rest with
        | .error e => .error e
        | .ok (v, r') => .ok (.char v, { ps with rest := r' })

/-- The rest of a group after its `(`. -/
def parseGroup : Nat → PS → Except B (Re × PS)
  | 0, _ => .error (msg "expression too nested")
  | f + 1, ps =>
    let close (x : Re) (cap : Option Nat) (ps' : PS) : Except B (Re × PS) :=
      if ps'.rest.head? == some (byte ')') then
        .ok ((match cap with | some n => .group n x | none => x), { ps' with rest := ps'.rest.drop 1 })
      else .error (msg "missing closing )")
    match ps.rest with
    | q :: r =>
      if q == byte '?' then
        match r with
        | c :: r' =>
          if c == byte ':' then
            match parseAlt f { ps with rest := r' } with
            | .error e => .error e
            | .ok (x, ps1) => close x none ps1
          else if c == byte 'P' && r'.head? == some (byte '<') then parseNamed f ps (r'.drop 1)
          else if c == byte '<' && (match r' with | d :: _ => d != byte '=' && d != byte '!' | [] => true) then parseNamed f ps r'
          else .error (msg "unsupported: group syntax")
        | [] => .error (msg "missing argument to repetition operator")
      else
        let n := ps.ncap + 1
        match parseAlt f { ps with ncap := n } with
        | .error e => .error e
        | .ok (x, ps1) => close x (some n) ps1
    | [] =>
      let n := ps.ncap + 1
      match parseAlt f { ps with ncap := n } with
      | .error e => .error e
      | .ok (x, ps1) => close x (some n) ps1

/-- A named group, after `(?P<` or `(?<`. -/
def parseNamed : Nat → PS → B → Except B (Re × PS)
  | 0, _, _ => .error (msg "expression too nested")
  | f + 1, ps, t =>
    let name := t.takeWhile (· != byte '>')
    let after := t.drop name.length
    if after.isEmpty || name.isEmpty || !name.all isNameByte then .error (msg "invalid named capture")
    else
      let n := ps.ncap + 1
      match parseAlt f { rest := after.drop 1, ncap := n, names := (n, name) :: ps.names } with
      | .error e => .error e
      | .ok (x, ps1) =>
        if ps1.rest.head? == some (byte ')') then .ok (.group n x, { ps1 with rest := ps1.rest.drop 1 })
        else .error (msg "missing closing )")
end

/-! ## The limits of Go

Go gives an error for a pattern that is too large (issue #70). The model must give an
error for each of them: if it compiled one, a proof that `MustCompile` does not panic, or
about the branch `err == nil`, would not be about Go. Go has three limits
(`regexp/syntax`, parse.go):

- the counts of nested repetitions with braces: along each chain of them, the product
  of the counts is at most 1000 (`repeatIsValid`, "invalid repeat count"; `repeatsOk`);
- the size of the compiled program: at most `maxSize` instructions (`calcSize`,
  "expression too large"; `goSize`);
- the height of the tree: at most 1000 (`calcHeight`, "expression nests too deeply"),
  and the number of runes in the tree. The model does not compute the height of the tree
  of Go: it gives an error for a pattern of more than 1000 bytes. The height of the tree
  of Go is at most the length of the pattern (each level of the tree takes at least one
  byte; `TestRegexpHeight` in `internal/translate` checks this on random patterns), and
  a pattern of 1000 bytes has at most 5000 runes in its classes. So this is an error
  where Go has none for a pattern of more than 1000 bytes (`docs/trust.md`). -/

/-- The most bytes of a pattern that the model compiles. -/
def maxLen : Nat := 1000

/-- Go `maxSize`: 128 MB of instructions of 40 bytes. -/
def maxSize : Nat := 128 * 2 ^ 20 / 40

/-- Go `calcSize`, on the tree of the model, where the repetitions with braces are
expanded. Go computes `x{n,m}` as the size of the expansion, so this is the size of Go,
or more: Go also merges alternatives (`a|b` is `[ab]`) and factors their prefixes. -/
def goSize : Re → Nat
  | .cat a b => a.goSize + b.goSize
  | .alt a b => a.goSize + b.goSize + 1
  | .group _ r => r.goSize + 2
  | .star _ r => r.goSize + 2
  | .plus _ r => r.goSize + 1
  | .plusIter _ r => r.goSize + 1
  | .quest _ r => r.goSize + 1
  | _ => 1

/-- The rest of a pattern after a class, from after its `[`. -/
def skipClass : Nat → Bool → B → B
  | 0, _, t => t
  | f + 1, first, t =>
    match t with
    | [] => []
    | c :: r =>
      if c == byte ']' && !first then r
      else if c == byte '\\' then skipClass f false (r.drop 1)
      else skipClass f false r

/-- Go `repeatIsValid(re, 1000)` for each repetition with braces, on a pattern that the
parser accepts. The need of an item is the least `n` for which Go accepts it: 0 for an
item with no braces in it, and for `x{n,m}` the count `m` (or `n` if there is no
maximum) times the need of `x`, and at least the count. `x{0}` needs 0 (Go does not look
in it), and `x{0,}` needs what `x` needs. `mx` is the largest need of the items of the
group so far, `last` the need of its last item, and `stack` the same for the groups
around it. Each repetition must need at most 1000. -/
def repeatsOk : Nat → B → List Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | _, [], _, _, _ => true
  | f + 1, c :: r, stack, mx, last =>
    if c == byte '\\' then
      -- Braces in a hex escape are not a counted repetition.
      let rest := match r with
        | 120 :: tail => ((hexEscape tail).map Prod.snd).getD tail
        | _ => r.drop 1
      repeatsOk f rest stack (max mx last) 0
    else if c == byte '[' then
      let r' := if r.head? == some (byte '^') then r.drop 1 else r
      repeatsOk f (skipClass (r'.length + 1) true r') stack (max mx last) 0
    else if c == byte '(' then repeatsOk f r (max mx last :: stack) 0 0
    else if c == byte ')' then
      match stack with
      | m :: s => repeatsOk f r s m (max mx last)
      | [] => false
    else if c == byte '|' then repeatsOk f r stack (max mx last) 0
    else if c == byte '*' || c == byte '+' || c == byte '?' then repeatsOk f r stack mx last
    else
      match parseBrace (c :: r) with
      | some (n, m, r') =>
        if m == 0 then repeatsOk f r' stack mx 0
        else if m < 0 && n == 0 then repeatsOk f r' stack mx last
        else
          let k := (if m < 0 then n else m).toNat
          let need := max k (k * last)
          if need > 1000 then false else repeatsOk f r' stack mx need
      | none => repeatsOk f r stack (max mx last) 0

/-- Go `regexp.Compile`: the compiled expression or the message of the error. -/
def compile (src : GoString) : Except B Regexp :=
  let t := src.data.toList
  if t.length > maxLen then .error (msg "unsupported: a pattern of more than 1000 bytes")
  else
  match parseAlt (2 * t.length + 10) ⟨t, 0, []⟩ with
  | .error e => .error e
  | .ok (x, ps) =>
    if !ps.rest.isEmpty then .error (msg "unexpected )")
    else if !repeatsOk (t.length + 1) t [] 0 0 then .error (msg "invalid repeat count")
    else if x.goSize > maxSize then .error (msg "expression too large")
    else if h : ps.ncap < 2 ^ 61 then .ok ⟨src, x, ps.ncap, ps.names.reverse, h⟩
    else .error (msg "too many capture groups")

open Lean Meta in
/-- Reduce the validity check for a literal pattern before `go_norm` visits
its bytes. Kernel reduction keeps the recursive parser out of the elaborator
and needs no native axiom. The translator emits `default` for the empty string. -/
dsimproc ↓ [go_simp] reduceCompileLit ((compile _).toBool) := fun e => do
  let_expr Except.toBool _ _ r := e | return .continue
  let_expr compile p := r | return .continue
  if e.hasFVar || e.hasMVar then return .continue
  unless p.isAppOf ``Inhabited.default do
    let_expr GoString.ofList bs _ := p | return .continue
    let some _ ← GoString.bytesLit? bs | return .continue
  let .ok b := Kernel.whnf (← getEnv) {} e | return .continue
  if b.isConstOf ``true || b.isConstOf ``false then return .done b
  return .continue

theorem compile_src (p : GoString) (r : Regexp) (h : compile p = .ok r) : r.src = p := by
  unfold compile at h
  simp only [] at h
  repeat (first | (split at h) | (cases h; rfl) | cases h)

/-- Consume separators while there is room for another field. Go skips a
match ending at zero and suppresses the suffix if the last match starts at EOF. -/
def splitFields (s : GoString) (beg lastStart remaining : Nat) : List Caps → List GoString
  | [] => if lastStart = s.data.size then [] else [sub s.data beg s.data.size]
  | c :: cs =>
    if remaining = 0 then
      if lastStart = s.data.size then [] else [sub s.data beg s.data.size]
    else
      let (a, b) := (span c 0).getD (0, 0)
      if b = 0 then splitFields s b a remaining cs
      else sub s.data beg a :: splitFields s b a (remaining - 1) cs

theorem splitFields_length (s : GoString) (beg lastStart remaining : Nat) (cs : List Caps) :
    (splitFields s beg lastStart remaining cs).length ≤ remaining + 1 := by
  induction cs generalizing beg lastStart remaining with
  | nil => simp [splitFields]; split <;> simp
  | cons c cs ih =>
    rw [splitFields]
    split
    · split <;> simp
    · dsimp
      split
      · apply ih
      · rw [List.length_cons]
        apply Nat.succ_le_succ
        exact Nat.le_trans (ih _ _ (remaining - 1)) (by omega)

/-- The maximum number of fields representable by the requested limit. -/
def splitLimit (n : Int64) : Nat := if n.toInt < 0 then 2 ^ 63 - 1 else n.toInt.toNat

def split (r : Regexp) (s : GoString) (n : Int64) : List GoString :=
  if n.toInt = 0 then []
  else if r.src.data.size > 0 ∧ s.data.size = 0 then [default]
  else
    let limit := if n.toInt < 0 then s.data.size + 1 else n.toInt.toNat
    splitFields s 0 0 (splitLimit n - 1) (allMatches r s.data limit)

theorem split_length (r : Regexp) (s : GoString) (n : Int64) :
    (split r s n).length ≤ splitLimit n := by
  unfold split
  split
  · simp
  · have h : 0 < splitLimit n := by unfold splitLimit; split <;> omega
    split
    · exact h
    · exact Nat.le_trans (splitFields_length _ _ _ (splitLimit n - 1) _) (by omega)

end Re

namespace Std

/-- A slice of a list: it panics at 2^63 elements, as `make` does. -/
def mkSlice {α : Type} (l : List α) : GoM (Slice α) :=
  if h : l.length < 2 ^ 63 then pure ⟨l.toArray, by simpa using h⟩ else throw (.panic "makeslice: len out of range")

@[spec] theorem mkSlice_spec {α : Type} (l : List α) :
    ⦃ l.length < 2 ^ 63 ⦄ mkSlice l ⦃ fun r => r.data.toList = l ⦄ := by
  vcgen [mkSlice]
  all_goals first | (simp; done) | omega

/-- The text of the error of a pattern: the message of Go, without its fragment. -/
def regexpError (m : List UInt8) : Err :=
  .new none (GoString.ofBytes (Re.msg "error parsing regexp: " ++ m))

/-- Go `regexp.Compile(p)`.
[Go 1.24.11, src/regexp/regexp.go:130–132](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L130-L132).
Status: assumption (supported syntax and size, abbreviated errors). -/
def regexpCompile (p : GoString) : GoM (Option Regexp × Option Err) :=
  match Re.compile p with
  | .ok r => pure (some r, none)
  | .error m => pure (none, some (regexpError m))

@[spec] theorem regexpCompile_spec (p : GoString) :
    ⦃ True ⦄ regexpCompile p
    ⦃ fun (r, e) => (r = none ↔ e ≠ none) ∧ (r ≠ none ↔ e = none) ∧
        (∀ x, r = some x → x.src = p) ∧
        (match Re.compile p with
         | .ok x => r = some x ∧ e = none
         | .error m => r = none ∧ e = some (regexpError m)) ⦄ := by
  refine triple_of ?_
  intro _
  unfold regexpCompile
  cases h : Re.compile p with
  | ok r =>
    exact ⟨_, rfl, by simp, by simp, (fun x hx => by cases hx; exact Re.compile_src p r h), rfl, rfl⟩
  | error m => exact ⟨_, rfl, by simp, by simp, (fun x hx => by cases hx), rfl, rfl⟩

/-- The `*Regexp` of a method: it panics if it is nil. -/
def reOrPanic (re : Option Regexp) : GoM Regexp :=
  match re with
  | some r => pure r
  | none => throw (.panic "invalid memory address or nil pointer dereference")

/-- Go `regexp.MustCompile(p)`: it panics if `p` is not a regular expression.
[Go 1.24.11, src/regexp/regexp.go:310–316](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L310-L316).
Status: assumption (supported syntax and size, abbreviated errors). -/
def regexpMustCompile (p : GoString) : GoM (Option Regexp) :=
  match Re.compile p with
  | .ok r => pure (some r)
  | .error _ => throw (.panic "regexp: Compile error")

@[spec] theorem regexpMustCompile_spec (p : GoString) :
    ⦃ (Re.compile p).toBool = true ⦄ regexpMustCompile p ⦃ fun r => r ≠ none ∧
        ∀ x, r = some x → x.src = p ∧ Re.compile p = .ok x ⦄ := by
  apply triple_of
  intro hpre
  unfold regexpMustCompile
  cases h : Re.compile p with
  | ok r => exact ⟨_, rfl, by simp, fun x hx => by cases hx; exact ⟨Re.compile_src p r h, rfl⟩⟩
  | error m => simp [h, Except.toBool] at hpre

/-- Go `re.MatchString(s)`.
[Go 1.24.11, src/regexp/regexp.go:526–528](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L526-L528).
Status: assumption (sufficient matcher fuel). -/
def regexpMatchString (re : Option Regexp) (s : GoString) : GoM Bool := do
  let r ← reOrPanic re
  pure (Re.search r s.data 0).isSome

@[spec] theorem regexpMatchString_spec (re : Option Regexp) (s : GoString) :
    ⦃ re ≠ none ⦄ regexpMatchString re s
    ⦃ fun ok => ∀ r, re = some r → ok = (Re.search r s.data 0).isSome ⦄ := by
  vcgen [regexpMatchString, reOrPanic]
  all_goals simp_all

/-- Go `re.Match(b)` searches the original bytes, including invalid UTF-8.
[Go 1.24.11, src/regexp/regexp.go:532–534](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L532-L534).
Status: assumption (sufficient matcher fuel). -/
def regexpMatch (re : Option Regexp) (b : Slice UInt8) : GoM Bool :=
  regexpMatchString re (GoString.ofSlice b)

@[spec] theorem regexpMatch_spec (re : Option Regexp) (b : Slice UInt8) :
    ⦃ re ≠ none ⦄ regexpMatch re b
    ⦃ fun ok => ∀ r, re = some r → ok = (Re.search r b.data 0).isSome ⦄ :=
  regexpMatchString_spec re (GoString.ofSlice b)

/-- Go `regexp.MatchString(pattern, s)`.
[Go 1.24.11, src/regexp/regexp.go:550–556](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L550-L556).
Status: assumption (supported patterns, abbreviated errors and sufficient matcher fuel). -/
def regexpMatchStringPat (p s : GoString) : GoM (Bool × Option Err) :=
  match Re.compile p with
  | .ok r => pure ((Re.search r s.data 0).isSome, none)
  | .error m => pure (false, some (regexpError m))

@[spec] theorem regexpMatchStringPat_spec (p s : GoString) :
    ⦃ True ⦄ regexpMatchStringPat p s ⦃ fun result =>
      match Re.compile p with
      | .ok r => result = ((Re.search r s.data 0).isSome, none)
      | .error m => result = (false, some (regexpError m)) ⦄ := by
  apply triple_of
  intro _
  unfold regexpMatchStringPat
  cases Re.compile p <;> exact ⟨_, rfl, rfl⟩

/-- Go `re.FindString(s)`: "" if there is no match.
[Go 1.24.11, src/regexp/regexp.go:844–851](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L844-L851).
Status: assumption (sufficient matcher fuel). -/
def regexpFindString (re : Option Regexp) (s : GoString) : GoM GoString := do
  let r ← reOrPanic re
  match Re.search r s.data 0 with
  | some c => pure (match Re.span c 0 with | some (a, b) => Re.sub s.data a b | none => default)
  | none => pure default

@[spec] theorem regexpFindString_spec (re : Option Regexp) (s : GoString) :
    ⦃ re ≠ none ⦄ regexpFindString re s
    ⦃ fun out => ∀ r, re = some r → out =
        match (Re.search r s.data 0).bind (fun c => Re.span c 0) with
        | some (a, b) => Re.sub s.data a b
        | none => default ⦄ := by
  vcgen [regexpFindString, reOrPanic]
  all_goals simp_all

/-- The groups of a match as strings: "" for a group that did not match. -/
def submatches (r : Regexp) (s : GoString) (c : Re.Caps) : List GoString :=
  (List.range (r.ncap + 1)).map fun n => match Re.span c n with | some (a, b) => Re.sub s.data a b | none => default

/-- The groups of a match as positions: -1 for a group that did not match. -/
def submatchIndex (r : Regexp) (c : Re.Caps) : List Int64 :=
  (List.range (r.ncap + 1)).flatMap fun n =>
    match Re.span c n with | some (a, b) => [Int64.ofNat a, Int64.ofNat b] | none => [-1, -1]

/-- The number of groups of a `*Regexp` (0 for nil). -/
def numSubexp (re : Option Regexp) : Nat := (re.map (·.ncap)).getD 0

theorem numSubexp_lt (re : Option Regexp) : numSubexp re < 2 ^ 61 := by
  cases re with
  | none => simp [numSubexp]
  | some r => simpa [numSubexp] using r.ncap_lt

/-- Go `re.FindStringSubmatch(s)`: nil (an empty slice) if there is no match.
[Go 1.24.11, src/regexp/regexp.go:1038–1051](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1038-L1051).
Status: assumption (sufficient matcher fuel). -/
def regexpFindStringSubmatch (re : Option Regexp) (s : GoString) : GoM (Slice GoString) := do
  let r ← reOrPanic re
  match Re.search r s.data 0 with
  | some c => mkSlice (submatches r s c)
  | none => pure default

theorem take_length_lt {α : Type} (l : List α) : (l.take (2 ^ 62)).length < 2 ^ 63 := by
  have := List.length_take_le (2 ^ 62) l
  omega

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul]; omega

theorem length_submatchIndex (r : Regexp) (c : Re.Caps) :
    (submatchIndex r c).length = (r.ncap + 1) * 2 := by
  have := length_flatMap_const (List.range (r.ncap + 1))
    (fun n => match Re.span c n with | some (a, b) => [Int64.ofNat a, Int64.ofNat b] | none => [-1, -1]) 2
    (fun n => by cases Re.span c n <;> rfl)
  simpa [submatchIndex] using this

theorem length_submatches (r : Regexp) (s : GoString) (c : Re.Caps) :
    (submatches r s c).length = r.ncap + 1 := by
  simp [submatches]

@[spec] theorem regexpFindStringSubmatch_spec (re : Option Regexp) (s : GoString) :
    ⦃ re ≠ none ⦄ regexpFindStringSubmatch re s
    ⦃ fun xs => (xs.size = 0 ∨ xs.size = numSubexp re + 1) ∧
        ∀ r, re = some r → xs.data.toList =
          ((Re.search r s.data 0).map (submatches r s)).getD [] ⦄ := by
  vcgen [regexpFindStringSubmatch, reOrPanic]
  all_goals first
    | (simp_all; done)
    | (rw [length_submatches]; have := (‹Regexp›).ncap_lt; omega)
    | (rename_i hpre hr c hc sl hsl
       right
       have h := congrArg List.length hsl
       rw [length_submatches] at h
       simp [numSubexp, hr]
       simpa using h)
    | (left; rfl)

/-- Go `re.FindStringSubmatchIndex(s)`: nil (an empty slice) if there is no match.
[Go 1.24.11, src/regexp/regexp.go:1058–1060](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1058-L1060).
Status: assumption (sufficient matcher fuel). -/
def regexpFindStringSubmatchIndex (re : Option Regexp) (s : GoString) : GoM (Slice Int64) := do
  let r ← reOrPanic re
  match Re.search r s.data 0 with
  | some c => mkSlice (submatchIndex r c)
  | none => pure default

/-- Go `re.FindStringIndex(s)`: nil (an empty slice) if there is no match.
[Go 1.24.11, src/regexp/regexp.go:857–863](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L857-L863).
Status: assumption (sufficient matcher fuel). -/
def regexpFindStringIndex (re : Option Regexp) (s : GoString) : GoM (Slice Int64) := do
  let r ← reOrPanic re
  match Re.search r s.data 0 with
  | some c => mkSlice (match Re.span c 0 with | some (a, b) => [Int64.ofNat a, Int64.ofNat b] | none => [])
  | none => pure default

@[spec] theorem regexpFindStringSubmatchIndex_spec (re : Option Regexp) (s : GoString) :
    ⦃ re ≠ none ⦄ regexpFindStringSubmatchIndex re s
    ⦃ fun xs => (xs.size = 0 ∨ xs.size = (numSubexp re + 1) * 2) ∧
        ∀ r, re = some r → xs.data.toList =
          ((Re.search r s.data 0).map (submatchIndex r)).getD [] ⦄ := by
  vcgen [regexpFindStringSubmatchIndex, reOrPanic]
  all_goals first
    | (simp; done)
    | (simp_all; done)
    | (rw [length_submatchIndex]; have h := Regexp.ncap_lt ‹Regexp›; omega)
    | (rename_i hpre hr c hc sl hsl
       right
       have h := congrArg List.length hsl
       rw [length_submatchIndex] at h
       simpa [numSubexp, hr] using h)
    | (left; rfl)

/-- Go `re.FindSubmatchIndex(b)` uses byte offsets and pads absent groups with (-1, -1).
[Go 1.24.11, src/regexp/regexp.go:1029–1031](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1029-L1031).
Status: assumption (sufficient matcher fuel). -/
def regexpFindSubmatchIndex (re : Option Regexp) (b : Slice UInt8) : GoM (Slice Int64) :=
  regexpFindStringSubmatchIndex re (GoString.ofSlice b)

@[spec] theorem regexpFindSubmatchIndex_spec (re : Option Regexp) (b : Slice UInt8) :
    ⦃ re ≠ none ⦄ regexpFindSubmatchIndex re b
    ⦃ fun xs => (xs.size = 0 ∨ xs.size = (numSubexp re + 1) * 2) ∧
        ∀ r, re = some r → xs.data.toList =
          ((Re.search r b.data 0).map (submatchIndex r)).getD [] ⦄ :=
  regexpFindStringSubmatchIndex_spec re (GoString.ofSlice b)

@[spec] theorem regexpFindStringIndex_spec (re : Option Regexp) (s : GoString) :
    ⦃ re ≠ none ⦄ regexpFindStringIndex re s ⦃ fun xs => (xs.size = 0 ∨ xs.size = 2) ∧
        ∀ r, re = some r → xs.data.toList =
          match (Re.search r s.data 0).bind (fun c => Re.span c 0) with
          | some (a, b) => [Int64.ofNat a, Int64.ofNat b]
          | none => [] ⦄ := by
  vcgen [regexpFindStringIndex, reOrPanic]
  all_goals first
    | (simp; done)
    | (simp_all; done)
    | (split <;> simp; done)
    | (rename_i h
       have len := congrArg List.length h
       split at len <;> simp only [Array.length_toList, List.length_cons, List.length_nil] at len <;> omega)

/-- Go `re.FindIndex(b)` returns byte offsets, even for invalid UTF-8.
[Go 1.24.11, src/regexp/regexp.go:831–837](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L831-L837).
Status: assumption (sufficient matcher fuel). -/
def regexpFindIndex (re : Option Regexp) (b : Slice UInt8) : GoM (Slice Int64) :=
  regexpFindStringIndex re (GoString.ofSlice b)

@[spec] theorem regexpFindIndex_spec (re : Option Regexp) (b : Slice UInt8) :
    ⦃ re ≠ none ⦄ regexpFindIndex re b ⦃ fun xs => (xs.size = 0 ∨ xs.size = 2) ∧
        ∀ r, re = some r → xs.data.toList =
          match (Re.search r b.data 0).bind (fun c => Re.span c 0) with
          | some (a, b) => [Int64.ofNat a, Int64.ofNat b]
          | none => [] ⦄ :=
  regexpFindStringIndex_spec re (GoString.ofSlice b)

/-- Shared sequence of matches for the string FindAll methods. A negative
limit allows one match at every byte boundary, including the final one. -/
def stringMatches (r : Regexp) (s : GoString) (n : Int64) : List Re.Caps :=
  let limit := if n < 0 then s.data.size + 1 else n.toInt.toNat
  Re.allMatches r s.data limit

private def matchResults {α : Type} (cs : List Re.Caps) (f : Re.Caps → α) : Slice α :=
  Slice.ofList ((cs.take (2 ^ 62)).map f) (by rw [List.length_map]; exact take_length_lt _)

private theorem matchResults_size {α : Type} (cs : List Re.Caps) (f : Re.Caps → α) :
    (matchResults cs f).size = (cs.take (2 ^ 62)).length := by
  simp [matchResults, Slice.size, Slice.ofList]

/-- Go `re.FindAllString(s, n)`.
[Go 1.24.11, src/regexp/regexp.go:1113–1125](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1113-L1125).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllString (re : Option Regexp) (s : GoString) (n : Int64) : GoM (Slice GoString) := do
  let r ← reOrPanic re
  pure (matchResults (stringMatches r s n) fun c =>
    match Re.span c 0 with | some (a, b) => Re.sub s.data a b | none => default)

@[spec] theorem regexpFindAllString_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ⦄ regexpFindAllString re s n
    ⦃ fun xs => ∀ r, re = some r →
        xs.size = ((stringMatches r s n).take (2 ^ 62)).length ∧
        xs.data.toList = ((stringMatches r s n).take (2 ^ 62)).map (fun c =>
          match Re.span c 0 with | some (a, b) => Re.sub s.data a b | none => default) ⦄ := by
  vcgen [regexpFindAllString, reOrPanic]
  all_goals simp_all [matchResults, Slice.ofList]

/-- A row begins with the whole match, followed by one string per group. -/
def submatchRow (r : Regexp) (s : GoString) (c : Re.Caps) : Slice GoString :=
  Slice.ofList (submatches r s c) (by rw [length_submatches]; have := r.ncap_lt; omega)

theorem submatchRow_size (r : Regexp) (s : GoString) (c : Re.Caps) :
    (submatchRow r s c).size = r.ncap + 1 := by
  simp [submatchRow, Slice.size, Slice.ofList, length_submatches]

/-- Go `re.FindAllStringSubmatch(s, n)` includes unmatched groups as empty strings.
[Go 1.24.11, src/regexp/regexp.go:1191–1209](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1191-L1209).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllStringSubmatch (re : Option Regexp) (s : GoString) (n : Int64) :
    GoM (Slice (Slice GoString)) := do
  let r ← reOrPanic re
  pure (matchResults (stringMatches r s n) (submatchRow r s))

@[spec] theorem regexpFindAllStringSubmatch_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ⦄ regexpFindAllStringSubmatch re s n
    ⦃ fun xs => ∀ r, re = some r →
        xs.size = ((stringMatches r s n).take (2 ^ 62)).length ∧
        xs.data.toList = ((stringMatches r s n).take (2 ^ 62)).map (submatchRow r s) ⦄ := by
  vcgen [regexpFindAllStringSubmatch, reOrPanic]
  all_goals simp_all [matchResults, Slice.ofList]

/-- A pair for the whole match, optionally followed by all the capture pairs. -/
def offsetRow (r : Regexp) (groups : Bool) (c : Re.Caps) : Slice Int64 :=
  if groups then
    Slice.ofList (submatchIndex r c) (by rw [length_submatchIndex]; have := r.ncap_lt; omega)
  else
    let (a, b) := (Re.span c 0).getD (0, 0)
    Slice.ofList [Int64.ofNat a, Int64.ofNat b]

def offsetRows (r : Regexp) (s : GoString) (n : Int64) (groups : Bool) : Slice (Slice Int64) :=
  matchResults (stringMatches r s n) (offsetRow r groups)

theorem offsetRows_size (r : Regexp) (s : GoString) (n : Int64) (groups : Bool) :
    (offsetRows r s n groups).size = ((stringMatches r s n).take (2 ^ 62)).length :=
  matchResults_size _ _

theorem offsetRows_width (r : Regexp) (s : GoString) (n : Int64) (groups : Bool)
    (row : Slice Int64) (h : row ∈ (offsetRows r s n groups).data.toList) :
    row.size = if groups then (r.ncap + 1) * 2 else 2 := by
  simp only [offsetRows, matchResults, Slice.ofList, List.toList_toArray, List.mem_map] at h
  obtain ⟨c, _, rfl⟩ := h
  cases groups <;> simp [offsetRow, Slice.size, Slice.ofList, length_submatchIndex]

/-- Go `re.FindAllStringIndex(s, n)` returns byte offsets for successive matches.
[Go 1.24.11, src/regexp/regexp.go:1131–1143](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1131-L1143).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllStringIndex (re : Option Regexp) (s : GoString) (n : Int64) :
    GoM (Slice (Slice Int64)) := do
  let r ← reOrPanic re
  pure (offsetRows r s n false)

@[spec] theorem regexpFindAllStringIndex_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ⦄ regexpFindAllStringIndex re s n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r s n false ⦄ := by
  vcgen [regexpFindAllStringIndex, reOrPanic]
  all_goals simp_all

/-- Go `re.FindAllIndex(b, n)` searches the same bytes as the string method.
[Go 1.24.11, src/regexp/regexp.go:1095–1107](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1095-L1107).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllIndex (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    GoM (Slice (Slice Int64)) :=
  regexpFindAllStringIndex re (GoString.ofSlice b) n

@[spec] theorem regexpFindAllIndex_spec (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    ⦃ re ≠ none ⦄ regexpFindAllIndex re b n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r (GoString.ofSlice b) n false ⦄ :=
  regexpFindAllStringIndex_spec re (GoString.ofSlice b) n

/-- Go `re.FindAllStringSubmatchIndex(s, n)` returns byte offsets for successive matches.
[Go 1.24.11, src/regexp/regexp.go:1216–1228](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1216-L1228).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllStringSubmatchIndex (re : Option Regexp) (s : GoString) (n : Int64) :
    GoM (Slice (Slice Int64)) := do
  let r ← reOrPanic re
  pure (offsetRows r s n true)

@[spec] theorem regexpFindAllStringSubmatchIndex_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ⦄ regexpFindAllStringSubmatchIndex re s n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r s n true ⦄ := by
  vcgen [regexpFindAllStringSubmatchIndex, reOrPanic]
  all_goals simp_all

/-- Go `re.FindAllSubmatchIndex(b, n)` searches the same bytes as the string method.
[Go 1.24.11, src/regexp/regexp.go:1173–1185](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1173-L1185).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllSubmatchIndex (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    GoM (Slice (Slice Int64)) :=
  regexpFindAllStringSubmatchIndex re (GoString.ofSlice b) n

@[spec] theorem regexpFindAllSubmatchIndex_spec (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    ⦃ re ≠ none ⦄ regexpFindAllSubmatchIndex re b n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r (GoString.ofSlice b) n true ⦄ :=
  regexpFindAllStringSubmatchIndex_spec re (GoString.ofSlice b) n

/-- Go `re.Split(s, n)` checks the zero limit before inspecting the receiver.
[Go 1.24.11, src/regexp/regexp.go:1246–1278](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1246-L1278).
Status: assumption (sufficient matcher fuel). -/
def regexpSplit (re : Option Regexp) (s : GoString) (n : Int64) : GoM (Slice GoString) := do
  if n = 0 then return default
  let r ← reOrPanic re
  mkSlice (Re.split r s n)

@[spec] theorem regexpSplit_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpSplit re s n
    ⦃ fun xs => xs.size ≤ Re.splitLimit n ⦄ := by
  vcgen [regexpSplit, reOrPanic]
  all_goals first
    | (simp; done)
    | (simp_all; done)
    | (apply Nat.lt_of_le_of_lt (Re.split_length _ _ _); unfold Re.splitLimit; split <;> have := n.toInt_lt <;> omega)
    | (rename_i xs hx; have h := Re.split_length ‹Regexp› s n; rw [← hx, Array.length_toList] at h; exact h)

/-- Exact fields, including the nil receiver with a zero limit. The registered
bound above is used directly by the proof of examples.regexps.Split. -/
theorem regexpSplit_exact (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpSplit re s n
    ⦃ fun xs => xs.data.toList = ((re.map fun r => Re.split r s n).getD []) ⦄ := by
  vcgen [regexpSplit, reOrPanic]
  all_goals first
    | (simp_all; done)
    | (cases re <;> simp_all [Re.split]; done)
    | (apply Nat.lt_of_le_of_lt (Re.split_length _ _ _); unfold Re.splitLimit; split <;> have := n.toInt_lt <;> omega)

/-- Unlike the pure byte projection used in specifications, the executable
method must panic if the result does not fit a Go int (#459). -/
def checkedReplacement (bs : Re.B) : GoM GoString :=
  if bs.length < 2 ^ 63 then pure (GoString.ofBytes bs)
  else throw (.panic "regexp: replacement output too long")

theorem checkedReplacement_overflow (bs : Re.B) (h : bs.length ≥ 2 ^ 63) :
    checkedReplacement bs = throw (.panic "regexp: replacement output too long") := by
  rw [checkedReplacement, ite_eq_right (Nat.not_lt.mpr h)]

theorem checkedReplacement_ok (bs : Re.B) (h : bs.length < 2 ^ 63) :
    checkedReplacement bs = pure (GoString.ofBytes bs) ∧
      (GoString.ofBytes bs).data.toList = bs :=
  ⟨by rw [checkedReplacement, ite_eq_left h], GoString.ofBytes_data h⟩

/-- Expand each template against its own match, using the source byte offsets. -/
def expandedBytes (r : Regexp) (src repl : Array UInt8) : Re.B :=
  let t := repl.toList
  Re.replaceAll r src (fun c => Re.expand r src c (t.length + 1) t)

def expandedReplacement (r : Regexp) (src repl : Array UInt8) : GoString :=
  GoString.ofBytes (expandedBytes r src repl)

/-- Sufficient size conditions, with an alternative for short templates.
The executable methods check the actual output length, not these bounds. -/
def expansionBound (s t : Nat) : Nat := (s + 3) * (s + (t + 2) * (s + t + 1)) + s

private theorem expansionBound_mono {s t a b : Nat} (hs : s ≤ a) (ht : t ≤ b) :
    expansionBound s t ≤ expansionBound a b :=
  Nat.add_le_add (Nat.mul_le_mul (by omega)
    (Nat.add_le_add hs (Nat.mul_le_mul (by omega) (by omega)))) hs

theorem expandedBytes_fit (r : Regexp) (src repl : Array UInt8)
    (h : (src.size < 2 ^ 20 ∧ repl.size < 2 ^ 20) ∨ (src.size < 2 ^ 29 ∧ repl.size < 16)) :
    (expandedBytes r src repl).length < 2 ^ 63 := by
  have hlen : (expandedBytes r src repl).length ≤ expansionBound src.size repl.size := by
    unfold expandedBytes expansionBound
    apply Re.replaceAll_length
    intro c
    simpa only [Array.length_toList] using Re.expand_length r src c (repl.toList.length + 1) repl.toList
  apply Nat.lt_of_le_of_lt hlen
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Nat.lt_of_le_of_lt (expansionBound_mono (Nat.le_of_lt hs) (Nat.le_of_lt ht)) (by decide)
  · exact Nat.lt_of_le_of_lt (expansionBound_mono (Nat.le_of_lt hs) (Nat.le_of_lt ht)) (by decide)

theorem literalBytes_fit (r : Regexp) (src repl : Array UInt8)
    (h : src.size < 2 ^ 30 ∧ repl.size < 2 ^ 30) :
    (Re.replaceAll r src (fun _ => repl.toList)).length < 2 ^ 63 := by
  have hl := Re.replaceAll_length r src (fun _ => repl.toList) repl.size (by simp)
  apply Nat.lt_of_le_of_lt hl
  have ht := Nat.mul_le_mul (show src.size + 3 ≤ 2 ^ 30 + 3 by omega)
    (show src.size + repl.size ≤ 2 ^ 31 by omega)
  omega

/-- Go `re.ReplaceAllString(src, repl)`: `$1` and `${name}` in `repl` are the groups.
[Go 1.24.11, src/regexp/regexp.go:572–581](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L572-L581).
Status: assumption (sufficient matcher fuel and Unicode 17 replacement names). -/
def regexpReplaceAllString (re : Option Regexp) (src repl : GoString) : GoM GoString := do
  let r ← reOrPanic re
  checkedReplacement (expandedBytes r src.data repl.data)

/-- Go `re.ReplaceAllLiteralString(src, repl)`.
[Go 1.24.11, src/regexp/regexp.go:586–590](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L586-L590).
Status: assumption (sufficient matcher fuel). -/
def regexpReplaceAllLiteralString (re : Option Regexp) (src repl : GoString) : GoM GoString := do
  let r ← reOrPanic re
  checkedReplacement (Re.replaceAll r src.data (fun _ => repl.data.toList))

@[spec] theorem regexpReplaceAllString_spec (re : Option Regexp) (src repl : GoString) :
    ⦃ re ≠ none ∧ ((src.size < 2 ^ 20 ∧ repl.size < 2 ^ 20) ∨ (src.size < 2 ^ 29 ∧ repl.size < 16)) ⦄
    regexpReplaceAllString re src repl
    ⦃ fun out => ∀ r, re = some r → out = expandedReplacement r src.data repl.data ⦄ := by
  apply triple_of
  rintro ⟨hne, h⟩
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨_, (checkedReplacement_ok _ (expandedBytes_fit r src.data repl.data h)).1, ?_⟩
  intro _ hr
  cases hr
  rfl

@[spec] theorem regexpReplaceAllLiteralString_spec (re : Option Regexp) (src repl : GoString) :
    ⦃ re ≠ none ∧ src.size < 2 ^ 30 ∧ repl.size < 2 ^ 30 ⦄ regexpReplaceAllLiteralString re src repl
    ⦃ fun out => ∀ r, re = some r →
      out = GoString.ofBytes (Re.replaceAll r src.data (fun _ => repl.data.toList)) ⦄ := by
  apply triple_of
  rintro ⟨hne, h⟩
  obtain ⟨r, rfl⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨_, (checkedReplacement_ok _ (literalBytes_fit r src.data repl.data h)).1, ?_⟩
  intro _ hr
  cases hr
  rfl

/-- Go `re.ReplaceAll(src, repl)` expands group references in the replacement bytes.
[Go 1.24.11, src/regexp/regexp.go:671–684](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L671-L684).
Status: assumption (sufficient matcher fuel and Unicode 17 replacement names). -/
def regexpReplaceAll (re : Option Regexp) (src repl : Slice UInt8) : GoM (Slice UInt8) := do
  let out ← regexpReplaceAllString re (GoString.ofSlice src) (GoString.ofSlice repl)
  pure out.toSlice

@[spec] theorem regexpReplaceAll_spec (re : Option Regexp) (src repl : Slice UInt8) :
    ⦃ re ≠ none ∧ ((src.size < 2 ^ 20 ∧ repl.size < 2 ^ 20) ∨ (src.size < 2 ^ 29 ∧ repl.size < 16)) ⦄
    regexpReplaceAll re src repl
    ⦃ fun out => ∀ r, re = some r → GoString.ofSlice out = expandedReplacement r src.data repl.data ⦄ := by
  vcgen [regexpReplaceAll]
  all_goals try solve | simp_all [GoString.ofSlice]

/-- Go `re.ReplaceAllLiteral(src, repl)` copies the replacement bytes without expanding groups.
[Go 1.24.11, src/regexp/regexp.go:689–693](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L689-L693).
Status: assumption (sufficient matcher fuel). -/
def regexpReplaceAllLiteral (re : Option Regexp) (src repl : Slice UInt8) : GoM (Slice UInt8) := do
  let out ← regexpReplaceAllLiteralString re (GoString.ofSlice src) (GoString.ofSlice repl)
  pure out.toSlice

@[spec] theorem regexpReplaceAllLiteral_spec (re : Option Regexp) (src repl : Slice UInt8) :
    ⦃ re ≠ none ∧ src.size < 2 ^ 30 ∧ repl.size < 2 ^ 30 ⦄ regexpReplaceAllLiteral re src repl
    ⦃ fun out => ∀ r, re = some r →
      GoString.ofSlice out = GoString.ofBytes (Re.replaceAll r src.data (fun _ => repl.data.toList)) ⦄ := by
  vcgen [regexpReplaceAllLiteral]
  all_goals try solve | simp_all [GoString.ofSlice]

/-- Go `re.NumSubexp()`.
[Go 1.24.11, src/regexp/regexp.go:337–339](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L337-L339).
Status: exact. -/
def regexpNumSubexp (re : Option Regexp) : GoM Int64 := do
  let r ← reOrPanic re
  pure (Int64.ofNat r.ncap)

@[spec] theorem regexpNumSubexp_spec (re : Option Regexp) :
    ⦃ re ≠ none ⦄ regexpNumSubexp re ⦃ fun n => n.toInt = (numSubexp re : Int) ∧ numSubexp re < 2 ^ 61 ⦄ := by
  vcgen [regexpNumSubexp, reOrPanic]
  all_goals first
    | (simp_all; done)
    | exact numSubexp_lt _
    | (rename_i hpre hr
       have := (‹Regexp›).ncap_lt
       simp only [Int64.toInt_ofNat', Int64.size, numSubexp, hr]
       simp only [Option.map_some, Option.getD_some]
       exact Int.bmod_eq_of_le (by omega) (by omega))

/-- Slot zero represents the whole match. Unnamed captures also have empty names. -/
def captureNames (r : Regexp) : List GoString :=
  default :: (List.range r.ncap).map fun i =>
    GoString.ofBytes (((r.names.find? fun p => p.1 == i + 1).map Prod.snd).getD [])

@[simp] theorem captureNames_length (r : Regexp) :
    (captureNames r).length = r.ncap + 1 := by simp [captureNames]

/-- Go `re.SubexpNames()` lists group names, starting with the unnamed whole match.
[Go 1.24.11, src/regexp/regexp.go:346–348](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L346-L348).
Status: exact. -/
def regexpSubexpNames (re : Option Regexp) : GoM (Slice GoString) := do
  let r ← reOrPanic re
  pure (Slice.ofList (captureNames r) (by rw [captureNames_length]; have := r.ncap_lt; omega))

@[spec] theorem regexpSubexpNames_spec (re : Option Regexp) :
    ⦃ re ≠ none ⦄ regexpSubexpNames re
    ⦃ fun xs => xs.size = numSubexp re + 1 ∧ ∀ r, re = some r → xs.data.toList = captureNames r ⦄ := by
  vcgen [regexpSubexpNames, reOrPanic]
  all_goals simp_all [numSubexp, Slice.ofList]

/-- idxOf selects the first occurrence even if several groups have the same name. -/
def captureIndex (r : Regexp) (name : GoString) : Int64 :=
  let i := (captureNames r).idxOf name
  if i < (captureNames r).length then Int64.ofNat i else -1

theorem captureIndex_bounds (r : Regexp) (name : GoString) :
    -1 ≤ (captureIndex r name).toInt ∧ (captureIndex r name).toInt ≤ (r.ncap : Int) := by
  simp only [captureIndex]
  split
  · rename_i h
    rw [captureNames_length] at h
    have := r.ncap_lt
    rw [Int64.toInt_ofNat', Int64.size, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  · simp

/-- Go checks for an empty name before dereferencing the receiver.
[Go 1.24.11, src/regexp/regexp.go:357–366](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L357-L366).
Status: exact. -/
def regexpSubexpIndex (re : Option Regexp) (name : GoString) : GoM Int64 := do
  if name = default then return -1
  let r ← reOrPanic re
  pure (captureIndex r name)

@[spec] theorem regexpSubexpIndex_spec (re : Option Regexp) (name : GoString) :
    ⦃ re ≠ none ∨ name = default ⦄ regexpSubexpIndex re name
    ⦃ fun i => -1 ≤ i.toInt ∧ i.toInt ≤ (numSubexp re : Int) ∧
      (name = default → i = -1) ∧ (∀ r, re = some r → name ≠ default → i = captureIndex r name) ⦄ := by
  vcgen [regexpSubexpIndex, reOrPanic]
  all_goals simp_all [numSubexp, captureIndex_bounds]

/-- Go `re.String()`: the pattern.
[Go 1.24.11, src/regexp/regexp.go:103–105](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L103-L105).
Status: exact. -/
def regexpString (re : Option Regexp) : GoM GoString := do
  let r ← reOrPanic re
  pure r.src

@[spec] theorem regexpString_spec (re : Option Regexp) :
    ⦃ re ≠ none ⦄ regexpString re ⦃ fun s => ∀ x, re = some x → s = x.src ⦄ := by
  vcgen [regexpString, reOrPanic]
  all_goals first
    | (simp_all; done)
    | (rename_i hpre hr x hx; rw [hr] at hx; cases hx; rfl)

/-- Insert a backslash before each regexp metacharacter, byte by byte. -/
def quoteMetaBytes (s : GoString) : List UInt8 :=
  s.data.toList.flatMap fun b =>
    if Re.byte '\\' == b || ".+*?()|[]{}^$".toList.any (fun c => Re.byte c == b) then [Re.byte '\\', b] else [b]

/-- Go `regexp.QuoteMeta(s)`: a backslash before each special character.
[Go 1.24.11, src/regexp/regexp.go:722–747](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L722-L747).
Status: exact. -/
def regexpQuoteMeta (s : GoString) : GoM GoString :=
  pure (GoString.ofBytes (quoteMetaBytes s))

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a
    omega

theorem ofBytes_size {l : List UInt8} (h : l.length < 2 ^ 63) : (GoString.ofBytes l).size = l.length := by
  have := congrArg List.length (GoString.ofBytes_data h)
  simpa using this

@[spec] theorem regexpQuoteMeta_spec (s : GoString) :
    ⦃ s.size < 2 ^ 62 ⦄ regexpQuoteMeta s ⦃ fun r => r.size ≤ 2 * s.size ∧
      r.data.toList = quoteMetaBytes s ⦄ := by
  apply triple_of
  intro hpre
  have hs : s.size = s.data.size := rfl
  have hl := length_flatMap_le s.data.toList
    (fun b => if Re.byte '\\' == b || ".+*?()|[]{}^$".toList.any (fun c => Re.byte c == b) then [Re.byte '\\', b] else [b]) 2
    (fun b => by split <;> simp)
  simp only [Array.length_toList] at hl
  have h2 : (quoteMetaBytes s).length < 2 ^ 63 := by
    unfold quoteMetaBytes
    omega
  refine ⟨_, rfl, ?_, GoString.ofBytes_data h2⟩
  change (GoString.ofBytes (quoteMetaBytes s)).size ≤ 2 * s.size
  rw [ofBytes_size h2]
  unfold quoteMetaBytes
  omega

end Std

end Go2Lean
