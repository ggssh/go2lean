/-
Reflection text for built-in Go types, unnamed composites and supported
named types (#618, #688, #791).
-/
import Go2Lean.Reflect
import Go2Lean.Strings

open Std.WP

namespace Go2Lean
namespace Reflect

/-- Indexed by reflect.Kind. Even kinds outside the supported Ty constructors
have names, including "ptr" for reflect.Pointer.
[Go 1.24.11, reflect/type.go:467–495](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L467-L495) -/
private def kindNames : List String :=
  ["invalid", "bool", "int", "int8", "int16", "int32", "int64",
   "uint", "uint8", "uint16", "uint32", "uint64", "uintptr",
   "float32", "float64", "complex64", "complex128", "array", "chan",
   "func", "interface", "map", "ptr", "slice", "string", "struct", "unsafe.Pointer"]

/-- Go checks the unsigned kind before converting it to a signed int for Itoa. -/
def kindBytes (k : UInt64) : List UInt8 :=
  match kindNames[k.toNat]? with
  | some s => s.toUTF8.toList
  | none => "kind".toUTF8.toList ++ (Strconv.itoa k.toInt64).data.toList

theorem kindBytes_unknown (k : UInt64) (hk : 27 ≤ k.toNat) :
    kindBytes k = "kind".toUTF8.toList ++ (Strconv.itoa k.toInt64).data.toList := by
  unfold kindBytes
  rw [List.getElem?_eq_none (show kindNames.length ≤ k.toNat from hk)]

theorem kindBytes_length_le (k : UInt64) : (kindBytes k).length ≤ 25 := by
  unfold kindBytes
  split
  · rename_i s h
    have hl : ∀ t ∈ kindNames, t.toUTF8.toList.length ≤ 25 := by decide +kernel
    exact hl s (List.mem_of_getElem? h)
  · have hl := (Strconv.natDigits_spec k.toInt64.toInt.natAbs).2.2.2 19 (by
      have := Int64.le_toInt k.toInt64
      have := Int64.toInt_lt k.toInt64
      have : (2 : Nat) ^ 63 < 10 ^ 19 := by decide
      omega)
    rw [List.length_append, Strconv.itoa_data,
      show "kind".toUTF8.toList.length = 4 by decide +kernel]
    split <;> (try simp only [List.length_cons]) <;> omega

/-- Predeclared and defined types have names. Unnamed composites do not. -/
def Ty.name : Ty → GoString
  | .namedScalar _ n _ _ | .namedStruct _ n _ | .namedInterface _ n _ => n
  | .ptr .. | .slice .. | .array .. | .map .. | .emptyInterface => default
  | t => GoString.ofBytes (kindBytes t.kind)

def Ty.pkgPath : Ty → GoString
  | .namedScalar p _ _ _ | .namedStruct p _ _ | .namedInterface p _ _ => p
  | _ => default

/-- The Go spelling of an unnamed composite includes its element type
and, for maps, its key type. -/
def Ty.stringBytes : Ty → List UInt8
  | .ptr t => 42 :: t.stringBytes
  | .slice t => [91, 93] ++ t.stringBytes
  | .array n t => [91] ++ Strconv.natDigits n ++ [93] ++ t.stringBytes
  | .map k v => "map[".toUTF8.toList ++ k.stringBytes ++ [93] ++ v.stringBytes
  | .emptyInterface => "interface {}".toUTF8.toList
  | .namedScalar _ _ text _ | .namedStruct _ _ text | .namedInterface _ _ text => text.data.toList
  | t => kindBytes t.kind

/-- A string snapshot returns its original bytes. The invalid Value and
other kinds have distinct display strings. -/
def Value.string? (v : Value) : Option GoString :=
  match v.ty with
  | none => some (GoString.ofBytes "<invalid Value>".toUTF8.toList)
  | some t =>
    if t.kind = 24 then do
      let .string x ← v.scalar | none
      pure x
    else
      let bytes := [60] ++ t.stringBytes ++ " Value>".toUTF8.toList
      if h : bytes.length < 2 ^ 63 then some (GoString.ofList bytes h) else none

end Reflect

namespace Std
open Reflect

/-- Go `reflect.Value.String`. Status: exact for snapshots of string
kind, the invalid Value, and other supported kinds with representable text.
[Go 1.24.11, reflect/value.go](https://github.com/golang/go/blob/go1.24.11/src/reflect/value.go) -/
def reflectValueString (v : Value) : GoM GoString :=
  match v.string? with
  | some s => pure s
  | none => throw (.panic "invalid reflect.Value.String")

@[spec] theorem reflectValueString_spec (v : Value) :
    ⦃ v.string? ≠ none ⦄ reflectValueString v ⦃ fun r => some r = v.string? ⦄ := by
  vcgen [reflectValueString] <;> simp_all

/-- Go `reflect.Kind.String`. Status: exact, including unknown uint64 kinds.
[Go 1.24.11, reflect/type.go:460–465](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L460-L465) -/
def reflectKindString (k : UInt64) : GoM GoString :=
  pure (GoString.ofBytes (kindBytes k))

@[spec] theorem reflectKindString_spec (k : UInt64) :
    ⦃ True ⦄ reflectKindString k ⦃ fun r => r.data.toList = kindBytes k ∧ r.size ≤ 25 ⦄ := by
  have h := kindBytes_length_le k
  refine triple_pure ⟨GoString.ofBytes_data (by omega), ?_⟩
  rw [GoString.size, ← Array.length_toList, GoString.ofBytes_data (by omega)]
  exact h

/-- Go `reflect.Type.Name`. Status: exact on supported types.
[Go 1.24.11, reflect/type.go:693–711](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L693-L711) -/
def reflectTypeName (t : Option Ty) : GoM GoString :=
  match t with
  | none => throw (.panic "invalid memory address or nil pointer dereference")
  | some ty => pure ty.name

@[spec] theorem reflectTypeName_spec (t : Option Ty) :
    ⦃ t ≠ none ⦄ reflectTypeName t ⦃ fun r => r = (t.map Ty.name).getD default ⦄ := by
  cases t <;> vcgen [reflectTypeName] <;> simp_all

/-- Go `reflect.Type.String`. Status: exact for supported types with
representable text. The length guard excludes arbitrarily large synthetic
trees that could not have come from a Go type descriptor.
[Go 1.24.11, reflect/type.go:569–575](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L569-L575) -/
def reflectTypeString (t : Option Ty) : GoM GoString :=
  match t with
  | none => throw (.panic "invalid memory address or nil pointer dereference")
  | some ty =>
    if h : ty.stringBytes.length < 2 ^ 63 then pure (GoString.ofList ty.stringBytes h)
    else throw (.panic "string concatenation too long")

@[spec] theorem reflectTypeString_spec (t : Option Ty) :
    ⦃ t ≠ none ∧ ((t.map Ty.stringBytes).getD []).length < 2 ^ 63 ⦄ reflectTypeString t
    ⦃ fun r => r.data.toList = (t.map Ty.stringBytes).getD [] ⦄ := by
  cases t <;> vcgen [reflectTypeString] <;> simp_all [GoString.ofList]

/-- Go `reflect.Type.PkgPath`. Status: exact on supported types.
[Go 1.24.11, reflect/type.go:678–687](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L678-L687) -/
def reflectTypePkgPath (t : Option Ty) : GoM GoString :=
  match t with
  | none => throw (.panic "invalid memory address or nil pointer dereference")
  | some ty => pure ty.pkgPath

@[spec] theorem reflectTypePkgPath_spec (t : Option Ty) :
    ⦃ t ≠ none ⦄ reflectTypePkgPath t ⦃ fun r => r = (t.map Ty.pkgPath).getD default ⦄ := by
  cases t <;> vcgen [reflectTypePkgPath] <;> simp_all

end Std
end Go2Lean
