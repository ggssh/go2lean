/- Read-only observations of flag.FlagSet. Registered names (Lookup) and
explicitly set names (NFlag) are distinct even when a flag has a default. -/
import Go2Lean.Str
import Go2Lean.Ptr

open Std.WP

namespace Go2Lean

structure FlagSet where
  name : GoString := default
  parsed : Bool := false
  args : Slice GoString := default
  registered : Slice GoString := default
  actual : Slice GoString := default
  deriving Repr, DecidableEq, Inhabited

namespace Std

def flagNewFlagSet (name : GoString) : GoM (Option FlagSet) :=
  pure (some { name })

@[spec] theorem flagNewFlagSet_spec (name : GoString) :
    ⦃ True ⦄ flagNewFlagSet name ⦃ fun r => r = some { name } ⦄ := by
  vcgen [flagNewFlagSet]

def flagSetName (fs : FlagSet) : GoM (GoString) := pure (fs.name)

@[spec] theorem flagSetName_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetName fs ⦃ fun r => r = fs.name ⦄ := by
  vcgen [flagSetName]

def flagSetParsed (fs : FlagSet) : GoM (Bool) := pure (fs.parsed)

@[spec] theorem flagSetParsed_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetParsed fs ⦃ fun r => r = fs.parsed ⦄ := by
  vcgen [flagSetParsed]

def flagSetNFlag (fs : FlagSet) : GoM (Int64) := pure (fs.actual.len)

@[spec] theorem flagSetNFlag_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetNFlag fs ⦃ fun r => r = fs.actual.len ⦄ := by
  vcgen [flagSetNFlag]

def flagSetNArg (fs : FlagSet) : GoM (Int64) := pure (fs.args.len)

@[spec] theorem flagSetNArg_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetNArg fs ⦃ fun r => r = fs.args.len ⦄ := by
  vcgen [flagSetNArg]

def flagSetArgs (fs : FlagSet) : GoM (Slice GoString) := pure (fs.args)

@[spec] theorem flagSetArgs_spec (fs : FlagSet) :
    ⦃ True ⦄ flagSetArgs fs ⦃ fun r => r = fs.args ⦄ := by
  vcgen [flagSetArgs]

def flagSetHas (fs : FlagSet) (name : GoString) : GoM (Bool) := pure (fs.registered.data.contains name)

@[spec] theorem flagSetHas_spec (fs : FlagSet) (name : GoString) :
    ⦃ True ⦄ flagSetHas fs name ⦃ fun r => r = fs.registered.data.contains name ⦄ := by
  vcgen [flagSetHas]

/-- Arg checks the sign before accessing the receiver, even for nil. -/
def flagSetArg (fs : Option FlagSet) (i : Int64) : GoM GoString := do
  if i.toInt < 0 then return default
  let f ← Ptr.get fs
  return f.args.data[i.toInt.toNat]?.getD default

@[spec] theorem flagSetArg_spec (fs : Option FlagSet) (i : Int64) :
    ⦃ i.toInt < 0 ∨ fs ≠ none ⦄ flagSetArg fs i
    ⦃ fun r => (i.toInt < 0 → r = default) ∧
      ∀ f, fs = some f → r = if i.toInt < 0 then default else
        f.args.data[i.toInt.toNat]?.getD default ⦄ := by
  vcgen [flagSetArg]
  all_goals simp_all <;> omega

end Std
end Go2Lean
