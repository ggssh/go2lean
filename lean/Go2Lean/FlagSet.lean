/- Read-only observations of flag.FlagSet. Registered names (Lookup) and
explicitly set names (NFlag) are distinct even when a flag has a default. -/
import Go2Lean.Str
import Go2Lean.Ptr

open Std.WP

namespace Go2Lean

/-- [Go 1.24.11 flag.Flag](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L408-L413).
Status: assumption. Only the three inert fields are visible. Value can invoke user code. -/
structure Flag where
  Name : GoString
  Usage : GoString
  DefValue : GoString
  deriving Repr, DecidableEq, Inhabited

inductive FlagValue where
  | bool (b : Bool)
  | int (i : Int64)
  | str (s : GoString)
  deriving Repr, DecidableEq, Inhabited

/-- [Go 1.24.11 flag.FlagSet](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L389-L405).
Status: assumption. One entry per map key. FlagMutation supplies the
parser for owned local sets. Callbacks and mutation through aliases are excluded. -/
structure FlagSet where
  name : GoString := default
  parsed : Bool := false
  args : Slice GoString := default
  registered : Slice (GoString × Flag) := default
  actual : Slice GoString := default
  values : List (GoString × FlagValue) := []
  deriving Repr, DecidableEq, Inhabited

namespace Std

/-- [Go 1.24.11 flag.NewFlagSet](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L1223-L1230).
Status: exact for these observations. The constant error policy affects parsing only. -/
def flagNewFlagSet (name : GoString) : GoM (Option FlagSet) :=
  pure (some { name })

@[spec] theorem flagNewFlagSet_spec (name : GoString) :
    ⦃ True ⦄ flagNewFlagSet name ⦃ fun r => r = some { name } ⦄ := by
  vcgen [flagNewFlagSet]

/-- [Go 1.24.11 flag.FlagSet.Name](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L439-L441).
Status: exact. -/
def flagSetName (fs : FlagSet) : GoM (GoString) := pure (fs.name)

@[spec] theorem flagSetName_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetName fs ⦃ fun r => r = fs.name ⦄ := by
  vcgen [flagSetName]

/-- [Go 1.24.11 flag.FlagSet.Parsed](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L1180-L1182).
Status: exact. -/
def flagSetParsed (fs : FlagSet) : GoM (Bool) := pure (fs.parsed)

@[spec] theorem flagSetParsed_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetParsed fs ⦃ fun r => r = fs.parsed ⦄ := by
  vcgen [flagSetParsed]

/-- [Go 1.24.11 flag.FlagSet.NFlag](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L711-L712).
Status: exact. Counts distinct explicitly set names, including repeated settings only once. -/
def flagSetNFlag (fs : FlagSet) : GoM (Int64) := pure (fs.actual.len)

@[spec] theorem flagSetNFlag_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetNFlag fs ⦃ fun r => r = fs.actual.len ⦄ := by
  vcgen [flagSetNFlag]

/-- [Go 1.24.11 flag.FlagSet.NArg](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L734-L735).
Status: exact. -/
def flagSetNArg (fs : FlagSet) : GoM (Int64) := pure (fs.args.len)

@[spec] theorem flagSetNArg_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetNArg fs ⦃ fun r => r = fs.args.len ⦄ := by
  vcgen [flagSetNArg]

/-- [Go 1.24.11 flag.FlagSet.Args](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L740-L741).
Status: exact for read-only arguments. -/
def flagSetArgs (fs : FlagSet) : GoM (Slice GoString) := pure (fs.args)

@[spec] theorem flagSetArgs_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetArgs fs ⦃ fun r => r = fs.args ⦄ := by
  vcgen [flagSetArgs]

/-- The original registration key can differ from the current Name field. -/
def flagLookup (fs : FlagSet) (key : GoString) : Option Flag :=
  (fs.registered.data.toList.find? (fun entry => entry.1 == key)).map Prod.snd

theorem flagLookup_mem (fs : FlagSet) (key : GoString) (flag : Flag)
    (h : flagLookup fs key = some flag) : (key, flag) ∈ fs.registered.data.toList := by
  obtain ⟨⟨k, v⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk : k = key := by simpa using List.find?_some hfind
  subst k
  exact List.mem_of_find?_eq_some hfind

/-- Lookup fails precisely when the registration key is absent, independently
of the set of flags explicitly assigned and the current Flag.Name. -/
@[go_simp] theorem flagLookup_none_iff (fs : FlagSet) (key : GoString) :
    flagLookup fs key = none ↔ ∀ f, (key, f) ∉ fs.registered.data.toList := by
  simp only [flagLookup, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h f hf
    simpa using h (key, f) hf
  · rintro h ⟨k, v⟩ hv
    have hk : k ≠ key := by
      rintro rfl
      exact h v hv
    simp [hk]

/-- For a snapshot of Go's formal map, each registered key determines
its metadata uniquely. No invariant on a synthetic list is assumed. -/
theorem flagLookup_registered (fs : FlagSet) (key : GoString) (f : Flag)
    (h : (key, f) ∈ fs.registered.data.toList)
    (hu : ∀ g, (key, g) ∈ fs.registered.data.toList → g = f) :
    flagLookup fs key = some f := by
  cases he : flagLookup fs key with
  | none => exact False.elim ((flagLookup_none_iff fs key).mp he f h)
  | some g => rw [hu g (flagLookup_mem fs key g he)]

/-- [Go 1.24.11 flag.FlagSet.Lookup](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L481-L485).
Status: exact for presence and read-only metadata. -/
def flagSetLookup (fs : FlagSet) (key : GoString) : GoM (Option Flag) :=
  pure (flagLookup fs key)

@[spec] theorem flagSetLookup_spec (fs : FlagSet) (key : GoString) :
    ⦃ True ⦄ flagSetLookup fs key ⦃ fun r => r = flagLookup fs key ⦄ := by
  vcgen [flagSetLookup]

/-- [Go 1.24.11 flag.FlagSet.Arg](https://github.com/golang/go/blob/go1.24.11/src/flag/flag.go#L717-L725).
Status: exact. The sign check precedes receiver access, even for nil. -/
def flagSetArg (fs : Option FlagSet) (i : Int64) : GoM GoString := do
  if i.toInt < 0 then return default
  let f ← Ptr.get fs
  return f.args.data[i.toInt.toNat]?.getD default

@[go_simp] theorem flagSetArg_negative (fs : Option FlagSet) (i : Int64) (h : i.toInt < 0) :
    flagSetArg fs i = .ok default := by
  simp [flagSetArg, h]
  rfl

@[go_simp] theorem flagSetArg_nil (i : Int64) (h : 0 ≤ i.toInt) :
    flagSetArg none i = .error (.panic "invalid memory address or nil pointer dereference") := by
  simp [flagSetArg, Int.not_lt.mpr h]
  rfl

/-- At and beyond NArg, Arg returns the empty string. -/
@[go_simp] theorem flagSetArg_past_end (fs : FlagSet) (i : Int64) (h : fs.args.len.toInt ≤ i.toInt) :
    flagSetArg (some fs) i = .ok default := by
  rw [Slice.toInt_len, Slice.size_eq] at h
  have hn : ¬ i.toInt < 0 := by omega
  have hi : fs.args.data.size ≤ i.toInt.toNat := by omega
  simp only [flagSetArg, hn, ite_false]
  change Except.ok (fs.args.data[i.toInt.toNat]?.getD default) = _
  rw [Array.getElem?_eq_none hi]
  rfl

theorem flagSetArg_in_range (fs : FlagSet) (i : Int64)
    (h : 0 ≤ i.toInt ∧ i.toInt < fs.args.len.toInt) :
    flagSetArg (some fs) i = .ok (fs.args.data[i.toInt.toNat]'(by
      rw [Slice.toInt_len, Slice.size_eq] at h
      omega)) := by
  rw [Slice.toInt_len, Slice.size_eq] at h
  have hi : i.toInt.toNat < fs.args.data.size := by omega
  simp only [flagSetArg, Int.not_lt.mpr h.1, ite_false]
  change Except.ok (fs.args.data[i.toInt.toNat]?.getD default) = _
  rw [Array.getElem?_eq_getElem hi]
  rfl

@[spec] theorem flagSetArg_spec (fs : Option FlagSet) (i : Int64) :
    ⦃ i.toInt < 0 ∨ fs ≠ none ⦄ flagSetArg fs i
    ⦃ fun r => (i.toInt < 0 → r = default) ∧
      ∀ f, fs = some f → r = if i.toInt < 0 then default else
        f.args.data[i.toInt.toNat]?.getD default ⦄ := by
  vcgen [flagSetArg]
  all_goals simp_all <;> omega

end Std
end Go2Lean
