/-
Local flag.FlagSet with ContinueOnError (Go src/flag/flag.go).
Only use for a fresh unaliased set and distinct, non-nil local destinations.
Write back defaults immediately and all values after every Parse, including
errors. No other destination writes, custom Value, Usage, output changes,
recovery, or sharing of mutable Args storage. Diagnostics must be unobservable
and finish normally. Error observations are limited to nil and ErrHelp.
-/
import Go2Lean.FlagSet
import Go2Lean.Errors
import Go2Lean.StringsMore

open Std.WP

namespace Go2Lean

def FlagValue.text : FlagValue → GoString
  | .bool b => Strconv.formatBool b
  | .int i => Strconv.formatInt i 10
  | .str s => s

/-- The built-in setters assign even when conversion fails (lines 128–179, 242). -/
def FlagValue.set (v : FlagValue) (arg : GoString) : FlagValue × Bool :=
  match v with
  | .bool _ =>
    let (b, err) := Strconv.parseBool arg
    (.bool b, err.isNone)
  | .int _ =>
    let (i, err) := Strconv.parseInt arg 0 64
    (.int i, err.isNone)
  | .str _ => (.str arg, true)

inductive FlagStatus where
  | ok | help | failed
  deriving Repr, DecidableEq, Inhabited

namespace FlagSet

def get (fs : FlagSet) (name : GoString) : Option FlagValue :=
  fs.values.lookup name

/-- Var (lines 1010–1038). The empty name is legal. -/
def validName (name : GoString) : Bool :=
  name.data[0]? != some 45 && !name.data.contains 61

def register (fs : FlagSet) (name : GoString) (v : FlagValue)
    (usage : GoString) : GoM FlagSet := do
  if !validName name || (fs.get name).isSome then
    throw (.panic "flag: invalid or repeated registration")
  let registered ← fs.registered.push (name, ⟨name, usage, v.text⟩)
  return {fs with registered, values := (name, v) :: fs.values}

@[spec] theorem register_spec (fs : FlagSet) (name : GoString) (v : FlagValue)
    (usage : GoString) :
    ⦃ validName name = true ∧ fs.get name = none ∧ fs.registered.size + 1 < 2^63 ⦄
    register fs name v usage
    ⦃ fun r => r.get name = some v ∧ r.actual = fs.actual ∧
      r.registered.data = fs.registered.data.push (name, ⟨name, usage, v.text⟩) ∧
      ∀ k, k ≠ name → r.get k = fs.get k ⦄ := by
  unfold register Slice.push
  vcgen
  all_goals simp_all [get, List.lookup] <;> grind

inductive Token where
  | stop | terminator | malformed
  | flag (name : GoString) (attached : Option GoString)

/-- Scan bytes so even non-UTF8 names and values round trip. -/
def token (word : GoString) : Token :=
  match word.data.toList with
  | 45 :: 45 :: [] => .terminator
  | 45 :: b :: bs =>
    let raw := if b == 45 then bs else b :: bs
    if raw.head? == some 45 || raw.head? == some 61 then .malformed
    else
      let (key, value, found) := Strings.cut (.ofBytes raw) (.ofString "=")
      .flag key (if found then some value else none)
  | _ => .stop

structure Scan where
  values : List (GoString × FlagValue)
  actual : List GoString

/-- A successful assignment counts once, even across multiple Parse calls. -/
def assign (s : Scan) (name : GoString) (old : FlagValue) (arg : GoString) : Scan × Bool :=
  let (v, ok) := old.set arg
  let actual := if ok && !s.actual.contains name then name :: s.actual else s.actual
  (⟨s.values.map (fun p => if p.1 == name then (name, v) else p), actual⟩, ok)

theorem assign_nodup (s : Scan) (name : GoString) (old : FlagValue) (arg : GoString)
    (h : s.actual.Nodup) : (assign s name old arg).1.actual.Nodup := by
  simp only [assign]
  split <;> simp_all

theorem assign_get (s : Scan) (name : GoString) (old : FlagValue) (arg : GoString)
    (h : s.values.lookup name = some old) :
    (assign s name old arg).1.values.lookup name = some (old.set arg).1 := by
  simp only [assign]
  generalize s.values = xs at h ⊢
  induction xs with
  | nil => simp at h
  | cons p ps ih =>
    by_cases he : p.1 = name
    · simp [he]
    · have hn : (name == p.1) = false := by simp [Ne.symm he]
      simp [he, hn, List.lookup] at h ⊢
      simpa using ih h

/-- parseOne (lines 1075–1153). Malformed syntax leaves the token in Args.
Unknown names and conversion errors consume the flag and any value read. -/
def scan (s : Scan) : List GoString → FlagStatus × List GoString × Scan
  | [] => (.ok, [], s)
  | word :: rest =>
    match token word with
    | .stop => (.ok, word :: rest, s)
    | .terminator => (.ok, rest, s)
    | .malformed => (.failed, word :: rest, s)
    | .flag key attached =>
      match s.values.lookup key with
      | none =>
        let help := key == .ofString "h" || key == .ofString "help"
        (if help then .help else .failed, rest, s)
      | some old =>
        let arg := match old with
          | .bool _ => some (attached.getD (.ofString "true"))
          | _ => attached
        match arg with
        | some a =>
          let (next, ok) := assign s key old a
          if ok then scan next rest else (.failed, rest, next)
        | none =>
          match rest with
          | [] => (.failed, [], s)
          | a :: tail =>
            let (next, ok) := assign s key old a
            if ok then scan next tail else (.failed, tail, next)

def result (fs : FlagSet) (argv : Slice GoString) :=
  scan ⟨fs.values, fs.actual.data.toList⟩ argv.data.toList

/-- Parse (lines 1153–1178) resets Args but keeps prior assignments. -/
def parse (fs : FlagSet) (argv : Slice GoString) : GoM (FlagStatus × FlagSet) :=
  let r := fs.result argv
  let rest := r.2.1
  let s := r.2.2
  if h : rest.length < 2^63 ∧ s.actual.length < 2^63 then
    let next := { fs with parsed := true, args := .ofList rest h.1, actual := .ofList s.actual h.2, values := s.values }
    pure (r.1, next)
  else throw (.panic "flag: too many entries")

@[spec] theorem parse_spec (fs : FlagSet) (argv : Slice GoString) :
    ⦃ (fs.result argv).2.1.length < 2^63 ∧ (fs.result argv).2.2.actual.length < 2^63 ⦄
    fs.parse argv
    ⦃ fun r => r.1 = (fs.result argv).1 ∧ r.2.parsed = true ∧
      r.2.name = fs.name ∧ r.2.registered = fs.registered ∧
      r.2.args.data.toList = (fs.result argv).2.1 ∧
      r.2.actual.data.toList = (fs.result argv).2.2.actual ∧
      r.2.values = (fs.result argv).2.2.values ⦄ := by
  vcgen [parse]
  all_goals simp_all [Slice.ofList]

end FlagSet

/-- Only nil and ErrHelp are observable. The diagnostic text on a parse
failure is outside the model. -/
def FlagStatus.err : FlagStatus → Option Err
  | .ok => none
  | .help => errorsSentinel "flag.ErrHelp" (.ofString "flag: help requested")
  | .failed => errorsNew default

@[go_simp] theorem FlagStatus.nil_iff (s : FlagStatus) : s.err = none ↔ s = .ok := by
  cases s <;> simp [err]

@[go_simp] theorem FlagStatus.help_iff (s : FlagStatus) :
    Err.isSentinel s.err "flag.ErrHelp" = true ↔ s = .help := by
  cases s <;> simp [err]

namespace Std

def flagMutInt (fs : FlagSet) (name : GoString) (fallback : Int64) : Int64 :=
  match fs.get name with
  | some (.int v) => v
  | _ => fallback

@[go_simp] theorem flagMutInt_get (fs : FlagSet) (name : GoString) (fallback v : Int64)
    (h : fs.get name = some (.int v)) : flagMutInt fs name fallback = v := by
  simp [flagMutInt, h]

def flagMutIntVar (fs : FlagSet) (name : GoString) (v : Int64) (usage : GoString) :
    GoM (Int64 × FlagSet) := do
  return (v, ← fs.register name (.int v) usage)

@[spec] theorem flagMutIntVar_spec (fs : FlagSet) (name : GoString) (v : Int64) (usage : GoString) :
    ⦃ FlagSet.validName name = true ∧ fs.get name = none ∧ fs.registered.size + 1 < 2^63 ⦄
    flagMutIntVar fs name v usage
    ⦃ fun r => r.1 = v ∧ r.2.get name = some (.int v) ∧
      r.2.actual = fs.actual ∧ r.2.registered.data = fs.registered.data.push
        (name, ⟨name, usage, (FlagValue.int v).text⟩) ∧
      ∀ k, k ≠ name → r.2.get k = fs.get k ⦄ := by
  vcgen [flagMutIntVar]
  all_goals grind

def flagMutBool (fs : FlagSet) (name : GoString) (fallback : Bool) : Bool :=
  match fs.get name with
  | some (.bool v) => v
  | _ => fallback

@[go_simp] theorem flagMutBool_get (fs : FlagSet) (name : GoString) (fallback v : Bool)
    (h : fs.get name = some (.bool v)) : flagMutBool fs name fallback = v := by
  simp [flagMutBool, h]

def flagMutBoolVar (fs : FlagSet) (name : GoString) (v : Bool) (usage : GoString) :
    GoM (Bool × FlagSet) := do
  return (v, ← fs.register name (.bool v) usage)

@[spec] theorem flagMutBoolVar_spec (fs : FlagSet) (name : GoString) (v : Bool) (usage : GoString) :
    ⦃ FlagSet.validName name = true ∧ fs.get name = none ∧ fs.registered.size + 1 < 2^63 ⦄
    flagMutBoolVar fs name v usage
    ⦃ fun r => r.1 = v ∧ r.2.get name = some (.bool v) ∧
      r.2.actual = fs.actual ∧ r.2.registered.data = fs.registered.data.push
        (name, ⟨name, usage, (FlagValue.bool v).text⟩) ∧
      ∀ k, k ≠ name → r.2.get k = fs.get k ⦄ := by
  vcgen [flagMutBoolVar]
  all_goals grind

def flagMutString (fs : FlagSet) (name : GoString) (fallback : GoString) : GoString :=
  match fs.get name with
  | some (.str v) => v
  | _ => fallback

@[go_simp] theorem flagMutString_get (fs : FlagSet) (name : GoString) (fallback v : GoString)
    (h : fs.get name = some (.str v)) : flagMutString fs name fallback = v := by
  simp [flagMutString, h]

def flagMutStringVar (fs : FlagSet) (name : GoString) (v : GoString) (usage : GoString) :
    GoM (GoString × FlagSet) := do
  return (v, ← fs.register name (.str v) usage)

@[spec] theorem flagMutStringVar_spec (fs : FlagSet) (name : GoString) (v : GoString) (usage : GoString) :
    ⦃ FlagSet.validName name = true ∧ fs.get name = none ∧ fs.registered.size + 1 < 2^63 ⦄
    flagMutStringVar fs name v usage
    ⦃ fun r => r.1 = v ∧ r.2.get name = some (.str v) ∧
      r.2.actual = fs.actual ∧ r.2.registered.data = fs.registered.data.push
        (name, ⟨name, usage, (FlagValue.str v).text⟩) ∧
      ∀ k, k ≠ name → r.2.get k = fs.get k ⦄ := by
  vcgen [flagMutStringVar]
  all_goals grind

/-- Return the updated set on error too. Even a failed conversion can
overwrite a destination, and earlier successful assignments remain visible. -/
def flagMutParse (fs : FlagSet) (argv : Slice GoString) : GoM (Option Err × FlagSet) := do
  let (status, next) ← fs.parse argv
  return (status.err, next)

@[spec] theorem flagMutParse_spec (fs : FlagSet) (argv : Slice GoString) :
    ⦃ (fs.result argv).2.1.length < 2^63 ∧ (fs.result argv).2.2.actual.length < 2^63 ⦄
    flagMutParse fs argv
    ⦃ fun r => r.1 = (fs.result argv).1.err ∧ r.2.parsed = true ∧
      r.2.name = fs.name ∧ r.2.registered = fs.registered ∧
      r.2.args.data.toList = (fs.result argv).2.1 ∧
      r.2.actual.data.toList = (fs.result argv).2.2.actual ∧
      r.2.values = (fs.result argv).2.2.values ⦄ := by
  vcgen [flagMutParse]
  all_goals grind

end Std
end Go2Lean
