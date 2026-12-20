/-
Models of `regexp` (issue #70): `regexp.Compile`, `regexp.MustCompile`,
`regexp.MatchString`, `regexp.QuoteMeta` and the methods `Longest`, `Match`, `MatchString`,
`FindString`, `FindIndex`, `FindStringIndex`, `FindStringSubmatch`, `FindSubmatchIndex`, `FindStringSubmatchIndex`,
`FindAllString`, `FindAllStringSubmatch`, `FindAllIndex`, `FindAllStringIndex`,
`FindAllSubmatchIndex`, `FindAllStringSubmatchIndex`, `Split`, `ReplaceAll`, `ReplaceAllString`, `ReplaceAllLiteral`, `ReplaceAllLiteralString`, `SubexpNames`, `SubexpIndex`, `NumSubexp`
and `String` of a `*regexp.Regexp`.

A `Regexp` stores a pattern, its syntax tree (`Re`) and the matching mode.
Both modes use the earliest start. By default, a backtracking matcher takes
the first successful path. After `Longest`, it prefers the latest end and
keeps the first path on ties, including its captures. The model updates a
single receiver. The translator must account for aliases and writes to it. The differential test compares the model with Go
on many patterns and inputs (`examples/regexps`). The result theorems specify the values
computed from this parser and matcher. Their agreement with Go is tested,
including capture offsets and zero-width matches in the regexpcaptures fixture.

The syntax that the model knows: a literal, `.`, a class `[a-z]` (with a
range, `^`, POSIX ASCII classes such as `[[:alpha:]]`, hex escapes `\x41` and `\x{1F600}`, and the escapes `\d \D \w \W \s \S` and a character), `^`, `$`,
`\A`, `\z`, `\b`, `\B`, a group `(…)`, `(?:…)`, `(?P<name>…)`, `(?<name>…)`,
a choice `|`, and the repetitions `* + ? {n} {n,} {n,m}` with the lazy forms.
Inline flags `i`, `m`, `s`, `U` can be set, cleared and scoped. Case-insensitive
matches use the Unicode 17 simple fold orbits shared with `strings.EqualFold`.
Unicode classes such as `\p{L}` use Go 1.27.4's names and Unicode 17 tables.
Other syntax such as `\Q…\E`
gives a compile error in the model, which Go may accept; the translator
rejects a constant pattern with such a syntax (see `docs/trust.md`).

The model has a fuel for the matcher: a match that needs more steps than the
fuel (a pattern with nested repetitions on a long text) can be missed.
The default matcher bounds depth per branch. Longest mode visits each
instruction at most once per byte position and uses a work bound based
on the number of instruction and position pairs. The text
of a compile error has the message of Go and not its fragment.

| Go | Model |
|---|---|
| `regexp.Compile(p)`, `regexp.MustCompile(p)` | `Std.regexpCompile`, `Std.regexpMustCompile` |
| `regexp.MatchString(p, s)`, `regexp.QuoteMeta(s)` | `Std.regexpMatchStringPat`, `Std.regexpQuoteMeta` |
| `re.Longest()` | `Std.regexpLongest` (updated receiver) |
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
import Std.Data.HashSet.Basic
import Std.Data.HashMap.Basic
import Go2Lean.Gen.Unicode
import Go2Lean.RegexpUnicode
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
  | foldChar (r : Nat)
  | foldCls (c : Cls)
  | bol
  | eol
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

/-- A `*regexp.Regexp`: the pattern, its tree, the groups and matching mode.
[Go 1.24.11, src/regexp/regexp.go:80–100](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L80-L100).
Status: assumption (supported patterns up to 1000 bytes). -/
structure Regexp where
  src : GoString
  prog : Re
  ncap : Nat
  names : List (Nat × List UInt8)
  ncap_lt : ncap < 2 ^ 61
  longest : Bool := false
  deriving DecidableEq

instance : Inhabited Regexp := ⟨⟨default, .empty, 0, [], by decide, false⟩⟩

instance : GoShow Regexp := ⟨fun _ => "{}"⟩

namespace Re

abbrev B := List UInt8
abbrev Caps := Array (Option Nat)

def byte (c : Char) : UInt8 := c.toNat.toUInt8
def msg (s : String) : B := s.toUTF8.toList

def inRanges (rs : List (Nat × Nat)) (r : Nat) : Bool := rs.any fun (lo, hi) => lo ≤ r && r ≤ hi

def clsHas (c : Cls) (r : Nat) : Bool :=
  (inRanges c.ranges r || c.nots.any fun g => !inRanges g r) != c.neg

/-- Least simple-fold equivalent from the same Unicode 17 tables as strings.EqualFold.
See [Go minFoldRune](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/parse.go#L378-L389).
Status: assumes Unicode 17. Simple folds never change the number of runes. -/
def foldKey (r : Nat) : Nat := Strings.caseLookup CaseData.fold r 0 CaseData.fold.size

/-- The other runes with each representative. CaseData.fold contains exactly
the non-representatives, packed as source * 2^21 + representative. -/
private def foldMembers : _root_.Std.HashMap Nat (List Nat) :=
  CaseData.fold.foldl (fun m entry =>
    let key := entry % 2097152
    m.insert key (entry / 2097152 :: m.getD key [])) {}

/-- Go folds a positive group before complementing it, then complements
the union for an outer caret. This matters for `(?i)[[:^lower:]]`.
[Go appendGroup](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/parse.go#L1616-L1634). -/
def foldClsHas (c : Cls) (r : Nat) : Bool :=
  let key := foldKey r
  let others := foldMembers.getD key []
  let has := fun rs => inRanges rs key || others.any (inRanges rs)
  (has c.ranges || c.nots.any fun g => !has g) != c.neg

theorem foldClsHas_of_key (c : Cls) (x y : Nat) (h : foldKey x = foldKey y) :
    foldClsHas c x = foldClsHas c y := by
  unfold foldClsHas
  rw [h]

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
    | .foldChar x =>
      if i < inp.size then
        let (r', w) := runeAt inp i
        if foldKey r' == foldKey x then k (i + w) c else none
      else none
    | .foldCls cl =>
      if i < inp.size then
        let (r', w) := runeAt inp i
        if foldClsHas cl r' then k (i + w) c else none
      else none
    | .bol => if i == 0 || inp.getD (i - 1) 0 == 10 then k i c else none
    | .eol => if i == inp.size || inp.getD i 0 == 10 then k i c else none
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

/-! ### Leftmost-longest search

Go's visited set is significant for captures. For example, in `(a*?)*`
the inner loop can be reached twice at one position. The first arrival
owns that state, even if the second path would also match the whole text.
Give every instruction an address so repeated subtrees and distinct copies
of a subexpression have separate states. -/

namespace Longest

inductive Inst where
  | accept
  | atom (x : Re) (next : Nat)
  | save (slot next : Nat)
  | branch (left right : Nat)
  deriving Inhabited

/-- Whether the compiler can reach the end without consuming a rune.
Assertions can be empty. A star of a nullable expression is compiled as
an optional plus, so its first choice and its loop have distinct addresses.
[Go 1.24.11, regexp/syntax/compile.go:233–263](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/compile.go#L233-L263). -/
def nullable : Re → Bool
  | .cat a b => nullable a && nullable b
  | .alt a b => nullable a || nullable b
  | .group _ x | .plus _ x | .plusIter _ x => nullable x
  | .char _ | .cls _ | .foldChar _ | .foldCls _ | .any => false
  | _ => true

def fork (greedy : Bool) (body next : Nat) : Inst :=
  if greedy then .branch body next else .branch next body

/-- Compile backwards with a known continuation address. Reserve the
branch before compiling a repeated body so the body can jump back to it.
[Go 1.24.11, regexp/syntax/compile.go:89–158](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/compile.go#L89-L158). -/
def emit : Re → Nat → Array Inst → Nat × Array Inst
  | .cat a b, next, code =>
    let (j, code) := emit b next code
    emit a j code
  | .alt a b, next, code =>
    let (i, code) := emit a next code
    let (j, code) := emit b next code
    (code.size, code.push (.branch i j))
  | .group n x, next, code =>
    let (i, code) := emit x code.size (code.push (.save (2*n+1) next))
    (code.size, code.push (.save (2*n) i))
  | .quest g x, next, code =>
    let (i, code) := emit x next code
    (code.size, code.push (fork g i next))
  | .plus g x, next, code | .plusIter g x, next, code =>
    let j := code.size
    let (i, code) := emit x j (code.push .accept)
    (i, code.set! j (fork g i next))
  | .star g x, next, code =>
    let j := code.size
    let (i, code) := emit x j (code.push .accept)
    let code := code.set! j (fork g i next)
    if nullable x then (code.size, code.push (fork g i next)) else (j, code)
  | x, next, code => (code.size, code.push (.atom x next))

/-- Strict improvement only. The first path wins when two matches have
the same end, irrespective of the lengths of their subexpressions. -/
def record (best : Option (Nat × Caps)) (i : Nat) (c : Caps) : Option (Nat × Caps) :=
  match best with
  | some (j, prev) => if j < i then some (i, c) else some (j, prev)
  | none => some (i, c)

theorem record_some (i j : Nat) (c prev : Caps) :
    record (some (j, prev)) i c = some (max j i, if j < i then c else prev) := by
  by_cases h : j < i
  · simp [record, h, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [record, h, Nat.max_eq_left (Nat.le_of_not_lt h)]

/-- Process the first branch before the second. Mark an instruction and
byte offset visited on entry, not when placing it on the stack. The stack
retains the captures of each alternative. Once a start position succeeds,
later starts cannot win.
[Go 1.24.11, regexp/backtrack.go:138–301](https://github.com/golang/go/blob/go1.24.11/src/regexp/backtrack.go#L138-L301)
and [the start loop](https://github.com/golang/go/blob/go1.24.11/src/regexp/backtrack.go#L325-L353).

There are at most code.size * (inp.size + 1) distinct states. Each can
push at most two jobs. Allow one initial job and one empty-stack step per
possible start. The visited set is shared across unsuccessful starts. -/
def search (re : Regexp) (inp : Array UInt8) (start : Nat) : Option Caps :=
  if inp.size < start then none else
  let (entry, code) := emit re.prog 0 #[.accept]
  let blank : Caps := Array.replicate (2 * (re.ncap + 1)) none
  let rec go : Nat → Nat → List (Nat × Nat × Caps) → Std.HashSet Nat →
      Option (Nat × Caps) → Option Caps
    | 0, _, _, _, _ => none
    | fuel + 1, s, [], seen, best =>
      match best with
      | some (i, c) => some ((c.set! 0 (some s)).set! 1 (some i))
      | none =>
        if s < inp.size then
          let s' := s + (runeAt inp s).2
          go fuel s' [(entry, s', blank)] seen none
        else none
    | fuel + 1, s, (pc, i, c) :: jobs, seen, best =>
      let key := i * code.size + pc
      if seen.contains key then go fuel s jobs seen best else
      let seen := seen.insert key
      match code[pc]! with
      | .accept =>
        if i = inp.size then some ((c.set! 0 (some s)).set! 1 (some i))
        else go fuel s jobs seen (record best i c)
      | .save n next => go fuel s ((next, i, c.set! n (some i)) :: jobs) seen best
      | .branch a b => go fuel s ((a, i, c) :: (b, i, c) :: jobs) seen best
      | .atom x next =>
        match run inp 1 x i c (fun j cs => some (j, cs)) with
        | some (j, cs) => go fuel s ((next, j, cs) :: jobs) seen best
        | none => go fuel s jobs seen best
  go (2 * (code.size + 1) * (inp.size + 1)) start [(entry, start, blank)] {} none

end Longest

/-- The leftmost match that starts at `start` or later: the groups as byte positions. -/
def search (re : Regexp) (inp : Array UInt8) (start : Nat) : Option Caps :=
  if re.longest then Longest.search re inp start else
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

/-- The parser stores the active modes in the enclosing group. Each atom
captures its own modes, so subsequent settings cannot change earlier atoms. -/
structure Flags where
  fold : Bool := false
  multiline : Bool := false
  dotNL : Bool := false
  ungreedy : Bool := false
  deriving Inhabited, DecidableEq

/-- Read the bytes following `(?`. A closing parenthesis changes the rest of
the current group, a colon opens a scoped group. A single minus must be
followed by at least one flag. See Go 1.24.11
[parsePerlFlags](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/parse.go#L1194-L1251). -/
def readFlags (mode : Flags) (clear seen : Bool) : B → Option (Flags × Bool × B)
  | [] => none
  | c :: rest =>
    if c == byte 'i' then readFlags { mode with fold := !clear } clear true rest
    else if c == byte 'm' then readFlags { mode with multiline := !clear } clear true rest
    else if c == byte 's' then readFlags { mode with dotNL := !clear } clear true rest
    else if c == byte 'U' then readFlags { mode with ungreedy := !clear } clear true rest
    else if c == byte '-' && !clear then readFlags mode true false rest
    else if (!clear || seen) && (c == byte ')' || c == byte ':') then some (mode, c == byte ')', rest)
    else none

/-- A standalone flag change is not an atom. A following repetition, if
present, applies to the previous atom (for instance `a(?U)+`). -/
def flagChange (mode : Flags) : B → Option (Flags × B)
  | 40 :: 63 :: t =>
    match readFlags mode false false t with
    | some (flags, true, rest) => some (flags, rest)
    | _ => none
  | _ => none

/-- Parsing a flag setting always consumes a nonempty prefix. -/
theorem readFlags_suffix (mode flags : Flags) (clear seen closed : Bool) (t tail : B)
    (h : readFlags mode clear seen t = some (flags, closed, tail)) :
    tail.length < t.length := by
  induction t generalizing mode clear seen with
  | nil => cases h
  | cons c rest ih =>
    rw [readFlags] at h
    split at h
    · exact Nat.lt_succ_of_lt (ih _ _ _ h)
    split at h
    · exact Nat.lt_succ_of_lt (ih _ _ _ h)
    split at h
    · exact Nat.lt_succ_of_lt (ih _ _ _ h)
    split at h
    · exact Nat.lt_succ_of_lt (ih _ _ _ h)
    split at h
    · exact Nat.lt_succ_of_lt (ih _ _ _ h)
    split at h
    · cases h; simp
    · cases h

/-- The state of the parser: the rest of the pattern, the groups and matching mode. -/
structure PS where
  rest : B
  ncap : Nat
  names : List (Nat × B)
  flags : Flags := {}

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

/-- The fourteen ASCII classes of Go 1.24.11
[src/regexp/syntax/perl_groups.go:34–133](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/perl_groups.go#L34-L133).
In particular, `[:space:]` includes vertical tab, unlike `\s`. -/
def posixClasses : List (B × List (Nat × Nat)) :=
  [(msg "alnum", [(48, 57), (65, 90), (97, 122)]),
   (msg "alpha", [(65, 90), (97, 122)]),
   (msg "ascii", [(0, 127)]),
   (msg "blank", [(9, 9), (32, 32)]),
   (msg "cntrl", [(0, 31), (127, 127)]),
   (msg "digit", [(48, 57)]),
   (msg "graph", [(33, 126)]),
   (msg "lower", [(97, 122)]),
   (msg "print", [(32, 126)]),
   (msg "punct", [(33, 47), (58, 64), (91, 96), (123, 126)]),
   (msg "space", [(9, 13), (32, 32)]),
   (msg "upper", [(65, 90)]),
   (msg "word", [(48, 57), (65, 90), (95, 95), (97, 122)]),
   (msg "xdigit", [(48, 57), (65, 70), (97, 102)])]

/-- Split the bytes after `[:` at the first `:]`. If it is absent the
opening bracket is an ordinary class character. -/
def posixName : B → Option (B × B)
  | [] => none
  | b :: bs =>
    if b = 58 ∧ bs.head? = some 93 then some ([], bs.drop 1)
    else (posixName bs).map fun (name, tail) => (b :: name, tail)

theorem posixName_split (t name tail : B) (h : posixName t = some (name, tail)) :
    t = name ++ 58 :: 93 :: tail := by
  induction t generalizing name with
  | nil => simp [posixName] at h
  | cons b bs ih =>
    rw [posixName] at h
    split at h
    · rename_i hp
      cases bs <;> simp_all
    · obtain ⟨⟨x, y⟩, hx, e⟩ := Option.map_eq_some_iff.mp h
      cases e
      simp [ih x hx]

/-- Go 1.24.11 [parseNamedClass](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/parse.go#L1595-L1614),
after `[:`. A leading caret complements just this group. Unknown names
with a closing delimiter are syntax errors. Status: exact for the default flags. -/
def parseNamedClass (t : B) : Except B (Option (List (Nat × Nat) × Bool × B)) :=
  match posixName t with
  | none => .ok none
  | some (raw, tail) =>
    let neg := raw.head? == some (byte '^')
    let name := if neg then raw.drop 1 else raw
    match posixClasses.find? (fun p => p.1 == name) with
    | none => .error (msg "invalid character class range")
    | some (_, rs) => .ok (some (rs, neg, tail))

/-- A parsed class consumes the exact name and terminator, leaving the
following class items intact. All positive ranges are confined to ASCII. -/
theorem parseNamedClass_spec (t tail : B) (rs : List (Nat × Nat)) (neg : Bool)
    (h : parseNamedClass t = .ok (some (rs, neg, tail))) :
    (∃ name, (name, rs) ∈ posixClasses ∧
      t = (if neg then byte '^' :: name else name) ++ 58 :: 93 :: tail) ∧
    ∀ p ∈ rs, p.1 ≤ p.2 ∧ p.2 < 128 := by
  unfold parseNamedClass at h
  split at h
  · cases h
  · rename_i raw rest hn
    have ht := posixName_split _ _ _ hn
    simp only [] at h
    split at h
    · cases h
    · rename_i key ranges hf
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have hk := List.find?_some hf
      simp only [beq_iff_eq] at hk
      constructor
      · refine ⟨key, hm, ?_⟩
        rw [ht, hk]
        cases raw with
        | nil => rfl
        | cons c cs =>
          by_cases hc : c = byte '^'
          · subst c; rfl
          · simp [hc]
      · have hall : posixClasses.all (fun p =>
            p.2.all (fun r => decide (r.1 ≤ r.2 ∧ r.2 < 128))) = true := by decide
        simp only [List.all_eq_true, decide_eq_true_eq] at hall
        exact hall _ hm

/-- Only a missing `:]` falls back to treating the opening bracket as a literal. -/
theorem parseNamedClass_fallback (t : B) :
    parseNamedClass t = .ok none ↔ posixName t = none := by
  unfold parseNamedClass
  cases h : posixName t with
  | none => simp
  | some p =>
    obtain ⟨raw, tail⟩ := p
    simp only []
    split <;> simp

/-- Non-ASCII runes, including the replacement rune for malformed bytes,
belong to a standalone POSIX group exactly when its name is negated. -/
theorem parseNamedClass_nonASCII (t tail : B) (rs : List (Nat × Nat)) (neg : Bool)
    (h : parseNamedClass t = .ok (some (rs, neg, tail))) (r : Nat) (hr : 128 ≤ r) :
    clsHas ⟨false, if neg then [] else rs, if neg then [rs] else []⟩ r = neg := by
  have hn : inRanges rs r = false := by
    simp only [inRanges, List.any_eq_false]
    intro p hp
    have := (parseNamedClass_spec _ _ _ _ h).2 p hp
    simp [show ¬ r ≤ p.2 by omega]
  cases neg <;> simp [clsHas, hn, show inRanges [] r = false from rfl]

/-- Perl shorthand or a Unicode group. Keep the unexpanded ranges here:
the matcher checks the entire fold orbit before any complement, including
when several kinds of group occur together inside a bracket. -/
def classEscape (t : B) : Except B (Option (List (Nat × Nat) × Bool × B)) :=
  match t with
  | 92 :: e :: rest =>
    if e == byte 'p' || e == byte 'P' then parseUnicodeClass t false
    else .ok ((perlClass e).map fun (rg, neg) => (rg, neg, rest))
  | _ => .ok none

/-- The class after `[` and the remaining input. See Go 1.24.11
[parseClass](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/parse.go#L1732-L1826). -/
def parseClass (_fuel : Nat) (t0 : B) (fold : Bool := false) : Except B (Re × B) :=
  let (neg, t1) := if t0.head? == some (byte '^') then (true, t0.drop 1) else (false, t0)
  let rec go : Nat → Bool → B → List (Nat × Nat) → List (List (Nat × Nat)) → Except B (Re × B)
    | 0, _, _, _, _ => .error (msg "class too long")
    | f + 1, first, t, rs, ns =>
      match t with
      | [] => .error (msg "missing closing ]")
      | c :: rest =>
        if c == byte ']' && !first then
          let cl : Cls := ⟨neg, rs, ns⟩
          .ok (if fold then .foldCls cl else .cls cl, rest)
        else
          let group := if c == byte '[' && rest.head? == some (byte ':') then
              parseNamedClass (rest.drop 1)
            else classEscape t
          match group with
          | .error e => .error e
          | .ok (some (rg, isNeg, tail)) =>
            if isNeg then go f false tail rs (rg :: ns) else go f false tail (rg ++ rs) ns
          | .ok none =>
            if c == byte '\\' && (match rest with | e :: _ => e == byte 'Q' | [] => false) then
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

/-- A repetition operator after an item. A trailing question mark toggles
the active greediness, including inside `(?U:...)`. See Go 1.24.11
[repeat](https://github.com/golang/go/blob/go1.24.11/src/regexp/syntax/parse.go#L403-L439). -/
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
      else .ok (mk (g != ps.flags.ungreedy), { ps with rest := r' })
    | none =>
      match parseBrace ps.rest with
      | none => .ok (x, ps)
      | some (mn, mx, r') =>
        if mn < 0 || mn > 1000 || mx > 1000 || (0 ≤ mx && mn > mx) then .error (msg "invalid repeat count")
        else
          let (g, r'') := if r'.head? == some (byte '?') then (false, r'.drop 1) else (true, r')
          if isRepeatAt r'' then .error (msg "invalid nested repetition operator")
          else .ok (applyBrace (g != ps.flags.ungreedy) x mn.toNat (if mx < 0 then 0 else mx.toNat) (mx < 0), { ps with rest := r'' })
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
        match flagChange ps.flags ps.rest with
        | some (flags, tail) =>
          let ps1 := { ps with rest := tail, flags := flags }
          match acc with
          | [] => parseConcat f ps1 []
          | x :: xs =>
            match parseRepeat x ps1 with
            | .error e => .error e
            | .ok (y, ps2) => parseConcat f ps2 (y :: xs)
        | none =>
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
        match parseClass (r.length + 2) r ps.flags.fold with
        | .error e => .error e
        | .ok (x, r') => .ok (x, { ps with rest := r' })
      else if c == byte '.' then
        .ok (if ps.flags.dotNL then .cls ⟨false, [(0, 0x10ffff)], []⟩ else .any, { ps with rest := r })
      else if c == byte '^' then .ok (if ps.flags.multiline then .bol else .bot, { ps with rest := r })
      else if c == byte '$' then .ok (if ps.flags.multiline then .eol else .eot, { ps with rest := r })
      else if c == byte '\\' then
        match r with
        | [] => .error (msg "trailing backslash at end of expression")
        | e :: r' =>
          match classEscape ps.rest with
          | .error err => .error err
          | .ok (some (rg, isNeg, tail)) =>
            let cl : Cls := ⟨isNeg, rg, []⟩
            .ok (if ps.flags.fold then .foldCls cl else .cls cl, { ps with rest := tail })
          | .ok none =>
            if e == byte 'b' then .ok (.wordB, { ps with rest := r' })
            else if e == byte 'B' then .ok (.notWordB, { ps with rest := r' })
            else if e == byte 'A' then .ok (.bot, { ps with rest := r' })
            else if e == byte 'z' then .ok (.eot, { ps with rest := r' })
            else if e == byte 'Q' || e == byte 'C' then
              .error (msg "unsupported: escape")
            else
              match escapeAt e r' with
              | some (v, r'') => .ok (if ps.flags.fold then .foldChar v else .char v, { ps with rest := r'' })
              | none => .error (msg "invalid escape sequence")
      else if c == byte '*' || c == byte '+' || c == byte '?' then .error (msg "missing argument to repetition operator")
      else if (parseBrace ps.rest).isSome then .error (msg "missing argument to repetition operator")
      else
        match literalRune ps.rest with
        | .error e => .error e
        | .ok (v, r') => .ok (if ps.flags.fold then .foldChar v else .char v, { ps with rest := r' })

/-- The rest of a group after its `(`. -/
def parseGroup : Nat → PS → Except B (Re × PS)
  | 0, _ => .error (msg "expression too nested")
  | f + 1, ps =>
    let close (x : Re) (cap : Option Nat) (ps' : PS) : Except B (Re × PS) :=
      if ps'.rest.head? == some (byte ')') then
        .ok ((match cap with | some n => .group n x | none => x), { ps' with rest := ps'.rest.drop 1, flags := ps.flags })
      else .error (msg "missing closing )")
    match ps.rest with
    | q :: r =>
      if q == byte '?' then
        match r with
        | c :: r' =>
          if c == byte 'P' && r'.head? == some (byte '<') then parseNamed f ps (r'.drop 1)
          else if c == byte '<' && (match r' with | d :: _ => d != byte '=' && d != byte '!' | [] => true) then parseNamed f ps r'
          else
            match readFlags ps.flags false false r with
            | some (flags, false, tail) =>
              match parseAlt f { ps with rest := tail, flags := flags } with
              | .error e => .error e
              | .ok (x, ps1) => close x none ps1
            | _ => .error (msg "invalid or unsupported Perl syntax")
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
      match parseAlt f { ps with rest := after.drop 1, ncap := n, names := (n, name) :: ps.names } with
      | .error e => .error e
      | .ok (x, ps1) =>
        if ps1.rest.head? == some (byte ')') then .ok (.group n x, { ps1 with rest := ps1.rest.drop 1, flags := ps.flags })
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
      -- Braces in hex escapes and Unicode classes are not counted repetitions.
      let rest := match r with
        | 120 :: tail => ((hexEscape tail).map Prod.snd).getD tail
        | 112 :: tail | 80 :: tail => ((UnicodeClass.splitName tail).map Prod.snd).getD tail
        | _ => r.drop 1
      repeatsOk f rest stack (max mx last) 0
    else if c == byte '[' then
      -- The first ] can close a POSIX group rather than the surrounding class.
      match parseClass (r.length + 2) r with
      | .error _ => false
      | .ok (_, tail) => repeatsOk f tail stack (max mx last) 0
    else if c == byte '(' then
      -- A flag setting leaves the preceding repetition on the stack.
      match flagChange {} (c :: r) with
      | some (_, tail) => repeatsOk f tail stack mx last
      | none => repeatsOk f r (max mx last :: stack) 0 0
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
  match parseAlt (2 * t.length + 10) ⟨t, 0, [], {}⟩ with
  | .error e => .error e
  | .ok (x, ps) =>
    if !ps.rest.isEmpty then .error (msg "unexpected )")
    else if !repeatsOk (t.length + 1) t [] 0 0 then .error (msg "invalid repeat count")
    else if x.goSize > maxSize then .error (msg "expression too large")
    else if h : ps.ncap < 2 ^ 61 then .ok ⟨src, x, ps.ncap, ps.names.reverse, h, false⟩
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

/-- Compile uses leftmost-first matching until the receiver is changed. -/
theorem compile_default (p : GoString) (r : Regexp) (h : compile p = .ok r) :
    r.longest = false := by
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

/-- Go `re.Longest()` sets a flag on the existing receiver. Return the
updated receiver for write-back. Status: exact for a single receiver
without concurrent use. Longest searches use the supported syntax and
the instruction-position bound in `Re.Longest.search`.
[Go 1.24.11, regexp/regexp.go:157–165](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L157-L165). -/
def regexpLongest (re : Option Regexp) : GoM (Option Regexp) := do
  let r ← reOrPanic re
  pure (some { r with longest := true })

@[spec] theorem regexpLongest_spec (re : Option Regexp) :
    ⦃ re ≠ none ⦄ regexpLongest re
    ⦃ fun out => out ≠ none ∧ ∀ r, re = some r → out = some { r with longest := true } ⦄ := by
  apply triple_of
  intro h
  cases re with
  | none => contradiction
  | some r => exact ⟨_, rfl, by simp, fun x hx => by cases hx; rfl⟩

theorem regexpLongest_nil :
    regexpLongest none = throw (.panic "invalid memory address or nil pointer dereference") := rfl

theorem regexpLongest_idempotent (re : Option Regexp) :
    (regexpLongest re >>= regexpLongest) = regexpLongest re := by
  cases re <;> rfl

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
  if n = 0 then return default
  let r ← reOrPanic re
  pure (matchResults (stringMatches r s n) fun c =>
    match Re.span c 0 with | some (a, b) => Re.sub s.data a b | none => default)

@[spec] theorem regexpFindAllString_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpFindAllString re s n
    ⦃ fun xs => ∀ r, re = some r →
        xs.size = ((stringMatches r s n).take (2 ^ 62)).length ∧
        xs.data.toList = ((stringMatches r s n).take (2 ^ 62)).map (fun c =>
          match Re.span c 0 with | some (a, b) => Re.sub s.data a b | none => default) ⦄ := by
  by_cases hz : n = 0
  · subst n
    refine triple_of fun _ => ⟨default, rfl, ?_⟩
    intro r _
    exact ⟨rfl, rfl⟩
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
  if n = 0 then return default
  let r ← reOrPanic re
  pure (matchResults (stringMatches r s n) (submatchRow r s))

@[spec] theorem regexpFindAllStringSubmatch_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpFindAllStringSubmatch re s n
    ⦃ fun xs => ∀ r, re = some r →
        xs.size = ((stringMatches r s n).take (2 ^ 62)).length ∧
        xs.data.toList = ((stringMatches r s n).take (2 ^ 62)).map (submatchRow r s) ⦄ := by
  by_cases hz : n = 0
  · subst n
    refine triple_of fun _ => ⟨default, rfl, ?_⟩
    intro r _
    exact ⟨rfl, rfl⟩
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
  if n = 0 then return default
  let r ← reOrPanic re
  pure (offsetRows r s n false)

@[spec] theorem regexpFindAllStringIndex_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpFindAllStringIndex re s n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r s n false ⦄ := by
  by_cases hz : n = 0
  · subst n
    refine triple_of fun _ => ⟨default, rfl, ?_⟩
    intro r _
    rfl
  vcgen [regexpFindAllStringIndex, reOrPanic]
  all_goals simp_all

/-- Go `re.FindAllIndex(b, n)` searches the same bytes as the string method.
[Go 1.24.11, src/regexp/regexp.go:1095–1107](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1095-L1107).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllIndex (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    GoM (Slice (Slice Int64)) :=
  regexpFindAllStringIndex re (GoString.ofSlice b) n

@[spec] theorem regexpFindAllIndex_spec (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpFindAllIndex re b n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r (GoString.ofSlice b) n false ⦄ :=
  regexpFindAllStringIndex_spec re (GoString.ofSlice b) n

/-- Go `re.FindAllStringSubmatchIndex(s, n)` returns byte offsets for successive matches.
[Go 1.24.11, src/regexp/regexp.go:1216–1228](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1216-L1228).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllStringSubmatchIndex (re : Option Regexp) (s : GoString) (n : Int64) :
    GoM (Slice (Slice Int64)) := do
  if n = 0 then return default
  let r ← reOrPanic re
  pure (offsetRows r s n true)

@[spec] theorem regexpFindAllStringSubmatchIndex_spec (re : Option Regexp) (s : GoString) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpFindAllStringSubmatchIndex re s n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r s n true ⦄ := by
  by_cases hz : n = 0
  · subst n
    refine triple_of fun _ => ⟨default, rfl, ?_⟩
    intro r _
    rfl
  vcgen [regexpFindAllStringSubmatchIndex, reOrPanic]
  all_goals simp_all

/-- Go `re.FindAllSubmatchIndex(b, n)` searches the same bytes as the string method.
[Go 1.24.11, src/regexp/regexp.go:1173–1185](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L1173-L1185).
Status: assumption (sufficient matcher fuel and at most 2^62 results). -/
def regexpFindAllSubmatchIndex (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    GoM (Slice (Slice Int64)) :=
  regexpFindAllStringSubmatchIndex re (GoString.ofSlice b) n

@[spec] theorem regexpFindAllSubmatchIndex_spec (re : Option Regexp) (b : Slice UInt8) (n : Int64) :
    ⦃ re ≠ none ∨ n = 0 ⦄ regexpFindAllSubmatchIndex re b n
    ⦃ fun xs => ∀ r, re = some r → xs = offsetRows r (GoString.ofSlice b) n true ⦄ :=
  regexpFindAllStringSubmatchIndex_spec re (GoString.ofSlice b) n

/-- The iteration guard in [Go 1.24.11, regexp.go:777](https://github.com/golang/go/blob/go1.24.11/src/regexp/regexp.go#L777)
comes before the first receiver access. All six FindAll forms with a
zero limit return the empty slice even when the receiver is nil. -/
theorem regexpFindAll_zero (re : Option Regexp) (s : GoString) (b : Slice UInt8) :
    regexpFindAllString re s 0 = .ok default ∧
    regexpFindAllStringIndex re s 0 = .ok default ∧
    regexpFindAllIndex re b 0 = .ok default ∧
    regexpFindAllStringSubmatch re s 0 = .ok default ∧
    regexpFindAllStringSubmatchIndex re s 0 = .ok default ∧
    regexpFindAllSubmatchIndex re b 0 = .ok default :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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
