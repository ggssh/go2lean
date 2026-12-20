/-
Reflection text for built-in Go types and unnamed composites (#618).
Names and package paths of user-defined types are outside Reflect.Ty.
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

/-- All supported types with an element are unnamed. The remaining types
are predeclared, including byte (uint8) and rune (int32). -/
def Ty.nameBytes (t : Ty) : List UInt8 :=
  if t.element = none then kindBytes t.kind else []

theorem Ty.nameBytes_length_le (t : Ty) : t.nameBytes.length ≤ 25 := by
  unfold nameBytes
  split
  · exact kindBytes_length_le _
  · decide

/-- The Go spelling of an unnamed composite includes its element type
and, for maps, its key type. -/
def Ty.stringBytes : Ty → List UInt8
  | .ptr t => 42 :: t.stringBytes
  | .slice t => [91, 93] ++ t.stringBytes
  | .array n t => [91] ++ Strconv.natDigits n ++ [93] ++ t.stringBytes
  | .map k v => "map[".toUTF8.toList ++ k.stringBytes ++ [93] ++ v.stringBytes
  | t => kindBytes t.kind

theorem Ty.nameBytes_eq_stringBytes (t : Ty) (h : t.element = none) :
    t.nameBytes = t.stringBytes := by
  cases t <;> first | rfl | contradiction

end Reflect

namespace Std
open Reflect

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
  | some ty => pure (GoString.ofBytes ty.nameBytes)

@[spec] theorem reflectTypeName_spec (t : Option Ty) :
    ⦃ t ≠ none ⦄ reflectTypeName t
    ⦃ fun r => r.data.toList = (t.map Ty.nameBytes).getD [] ⦄ := by
  cases t with
  | none => vcgen [reflectTypeName]; contradiction
  | some ty =>
    have h := ty.nameBytes_length_le
    vcgen [reflectTypeName]
    exact GoString.ofBytes_data (by omega)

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

/-- Go `reflect.Type.PkgPath`. Status: exact. Both predeclared types and
unnamed composites have an empty package path.
[Go 1.24.11, reflect/type.go:678–687](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L678-L687) -/
def reflectTypePkgPath (t : Option Ty) : GoM GoString :=
  if t = none then throw (.panic "invalid memory address or nil pointer dereference")
  else pure default

@[spec] theorem reflectTypePkgPath_spec (t : Option Ty) :
    ⦃ t ≠ none ⦄ reflectTypePkgPath t ⦃ fun r => r = default ⦄ := by
  vcgen [reflectTypePkgPath] <;> simp_all

end Std
end Go2Lean
