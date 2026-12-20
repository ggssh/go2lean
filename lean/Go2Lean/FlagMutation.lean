/-
Local flag.FlagSet with ContinueOnError (Go src/flag/flag.go).
Only use for a fresh unaliased set and distinct, non-nil local destinations.
Write back defaults immediately and all values after every Parse, including
errors. No other destination writes, custom Value, Usage, output changes,
recovery, or sharing of mutable Args storage. Diagnostics must be unobservable
and finish normally. Error observations are limited to nil and ErrHelp.
-/
import Go2Lean.FlagSet
import Go2Lean.StringsMore

open Std.WP

namespace Go2Lean

inductive FlagValue where
  | bool (b : Bool)
  | int (i : Int64)
  | str (s : GoString)
  deriving Repr, DecidableEq, Inhabited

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

structure FlagMutation where
  view : FlagSet
  values : List (GoString × FlagValue) := []
  deriving Repr, DecidableEq, Inhabited

namespace FlagMutation

def new (name : GoString) : FlagMutation := { view := { name } }

def get (fs : FlagMutation) (name : GoString) : Option FlagValue :=
  fs.values.lookup name

/-- Var (lines 1010–1038). The empty name is legal. -/
def validName (name : GoString) : Bool :=
  name.data[0]? != some 45 && !name.data.contains 61

def register (fs : FlagMutation) (name : GoString) (v : FlagValue)
    (usage : GoString) : GoM FlagMutation := do
  if !validName name || (fs.get name).isSome then
    throw (.panic "flag: invalid or repeated registration")
  let registered ← fs.view.registered.push (name, ⟨name, usage, v.text⟩)
  return ⟨{fs.view with registered}, (name, v) :: fs.values⟩

@[spec] theorem register_spec (fs : FlagMutation) (name : GoString) (v : FlagValue)
    (usage : GoString) :
    ⦃ validName name = true ∧ fs.get name = none ∧ fs.view.registered.size + 1 < 2^63 ⦄
    register fs name v usage
    ⦃ fun r => r.get name = some v ∧ r.view.actual = fs.view.actual ∧
      r.view.registered.data = fs.view.registered.data.push (name, ⟨name, usage, v.text⟩) ∧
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

def result (fs : FlagMutation) (argv : Slice GoString) :=
  scan ⟨fs.values, fs.view.actual.data.toList⟩ argv.data.toList

/-- Parse (lines 1153–1178) resets Args but keeps prior assignments. -/
def parse (fs : FlagMutation) (argv : Slice GoString) : GoM (FlagStatus × FlagMutation) :=
  let r := fs.result argv
  let rest := r.2.1
  let s := r.2.2
  if h : rest.length < 2^63 ∧ s.actual.length < 2^63 then
    pure (r.1, ⟨{ fs.view with parsed := true, args := .ofList rest h.1, actual := .ofList s.actual h.2 }, s.values⟩)
  else throw (.panic "flag: too many entries")

@[spec] theorem parse_spec (fs : FlagMutation) (argv : Slice GoString) :
    ⦃ (fs.result argv).2.1.length < 2^63 ∧ (fs.result argv).2.2.actual.length < 2^63 ⦄
    fs.parse argv
    ⦃ fun r => r.1 = (fs.result argv).1 ∧ r.2.view.parsed = true ∧
      r.2.view.name = fs.view.name ∧ r.2.view.registered = fs.view.registered ∧
      r.2.view.args.data.toList = (fs.result argv).2.1 ∧
      r.2.view.actual.data.toList = (fs.result argv).2.2.actual ∧
      r.2.values = (fs.result argv).2.2.values ⦄ := by
  vcgen [parse]
  all_goals simp_all [Slice.ofList]

end FlagMutation
end Go2Lean
