/-
Read-only type metadata for reflect, Go 1.24.11 (#618).

The translator evaluates the argument before supplying its dynamic type.
Only a nil interface gives none. A typed nil pointer, slice or map still
has a type. A tag must describe the Go type before lowering to Lean
(in particular int != int64 and byte = uint8). Allow only the builtins
and unnamed composites below, with valid array lengths and comparable
map keys. Named struct and interface descriptors can come from a
concrete pointer. Inputs of unknown dynamic type are rejected.

This is a projection to metadata. It cannot support Value equality, payload
access, address observations or mutation. Panic messages are diagnostic
only. The supported observations are the metadata and whether a call panics.
-/
import Go2Lean.Slices

open Std.WP

namespace Go2Lean.Reflect

/-- Structural equality is Go type identity on this restricted domain.
Array lengths fit a Go int and map keys must be comparable. The name and
path of each represented named declaration determine its identity. The
translator supplies the same display text for every use of that declaration. -/
inductive Ty where
  | bool | int | int8 | int16 | int32 | int64
  | uint | uint8 | uint16 | uint32 | uint64 | uintptr
  | float32 | float64 | complex64 | complex128 | string
  | ptr (elem : Ty)
  | slice (elem : Ty)
  | array (length : Nat) (elem : Ty)
  | map (key elem : Ty)
  | namedStruct (pkgPath name text : GoString)
  | namedInterface (pkgPath name text : GoString)
  deriving DecidableEq, Repr

/-- [Go Kind constants](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L268-L307).
Keep the unused numbers for chan and func reserved. -/
def Ty.kind : Ty → UInt64
  | .bool => 1 | .int => 2 | .int8 => 3 | .int16 => 4 | .int32 => 5 | .int64 => 6
  | .uint => 7 | .uint8 => 8 | .uint16 => 9 | .uint32 => 10 | .uint64 => 11 | .uintptr => 12
  | .float32 => 13 | .float64 => 14 | .complex64 => 15 | .complex128 => 16
  | .array .. => 17 | .namedInterface .. => 20 | .map .. => 21
  | .ptr .. => 22 | .slice .. => 23 | .string => 24 | .namedStruct .. => 25

def Ty.element : Ty → Option Ty
  | .ptr t | .slice t | .array _ t | .map _ t => some t
  | _ => none

def Ty.mapKey : Ty → Option Ty
  | .map k _ => some k
  | _ => none

def Ty.arrayLen : Ty → Option Nat
  | .array n _ => some n
  | _ => none

/-- The invalid zero Value has no dynamic type. Deliberately no equality
instance: two different values can have the same metadata. -/
structure Value where
  ty : Option Ty := none
  deriving Inhabited, Repr

theorem kind_invalid_iff (v : Value) :
    (v.ty.map Ty.kind).getD 0 = 0 ↔ v.ty = none := by
  cases v with
  | mk t =>
    cases t with
    | none => simp
    | some t => cases t <;> simp [Ty.kind]

end Go2Lean.Reflect

namespace Go2Lean.Std
open Go2Lean.Reflect

/-- Go [ValueOf](https://github.com/golang/go/blob/go1.24.11/src/reflect/value.go).
Status: exact for metadata observations. -/
def reflectValueOf (t : Option Ty) : GoM Value := pure ⟨t⟩

@[spec] theorem reflectValueOf_spec (t : Option Ty) :
    ⦃ True ⦄ reflectValueOf t ⦃ fun v => v = ⟨t⟩ ⦄ := triple_pure rfl

/-- Go [TypeOf](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go).
Status: exact on represented dynamic types. -/
def reflectTypeOf (t : Option Ty) : GoM (Option Ty) := pure t

@[spec] theorem reflectTypeOf_spec (t : Option Ty) :
    ⦃ True ⦄ reflectTypeOf t ⦃ fun r => r = t ⦄ := triple_pure rfl

def reflectValueIsValid (v : Value) : GoM Bool := pure v.ty.isSome

@[spec] theorem reflectValueIsValid_spec (v : Value) :
    ⦃ True ⦄ reflectValueIsValid v ⦃ fun ok => ok = v.ty.isSome ⦄ := triple_pure rfl

def reflectValueKind (v : Value) : GoM UInt64 := pure ((v.ty.map Ty.kind).getD 0)

@[spec] theorem reflectValueKind_spec (v : Value) :
    ⦃ True ⦄ reflectValueKind v ⦃ fun k => k = (v.ty.map Ty.kind).getD 0 ⦄ := triple_pure rfl

/-- Unlike Kind, Type panics for the invalid Value. -/
def reflectValueType (v : Value) : GoM (Option Ty) :=
  if v.ty = none then throw (.panic "reflect: call of reflect.Value.Type on zero Value")
  else pure v.ty

@[spec] theorem reflectValueType_spec (v : Value) :
    ⦃ v.ty ≠ none ⦄ reflectValueType v ⦃ fun t => t = v.ty ⦄ := by
  vcgen [reflectValueType] <;> simp_all

def reflectTypeKind (t : Option Ty) : GoM UInt64 :=
  if t = none then throw (.panic "invalid memory address or nil pointer dereference") else pure ((t.map Ty.kind).getD 0)

@[spec] theorem reflectTypeKind_spec (t : Option Ty) :
    ⦃ t ≠ none ⦄ reflectTypeKind t ⦃ fun k => k = (t.map Ty.kind).getD 0 ⦄ := by
  vcgen [reflectTypeKind] <;> simp_all

/-- Type.Elem reads type metadata, even for a typed nil pointer.
Value.Elem would need the value itself and is outside this projection. -/
def reflectTypeElem (t : Option Ty) : GoM (Option Ty) :=
  let r := t.bind Ty.element
  if r = none then throw (.panic "invalid reflect.Type.Elem") else pure r

@[spec] theorem reflectTypeElem_spec (t : Option Ty) :
    ⦃ t.bind Ty.element ≠ none ⦄ reflectTypeElem t
    ⦃ fun r => r = t.bind Ty.element ⦄ := by
  vcgen [reflectTypeElem] <;> simp_all

def reflectTypeKey (t : Option Ty) : GoM (Option Ty) :=
  let r := t.bind Ty.mapKey
  if r = none then throw (.panic "invalid reflect.Type.Key") else pure r

@[spec] theorem reflectTypeKey_spec (t : Option Ty) :
    ⦃ t.bind Ty.mapKey ≠ none ⦄ reflectTypeKey t
    ⦃ fun r => r = t.bind Ty.mapKey ⦄ := by
  vcgen [reflectTypeKey] <;> simp_all

def reflectTypeLen (t : Option Ty) : GoM Int64 :=
  match t.bind Ty.arrayLen with
  | some n => pure (Int64.ofNat n)
  | none => throw (.panic "invalid reflect.Type.Len")

@[spec] theorem reflectTypeLen_spec (t : Option Ty) :
    ⦃ t.bind Ty.arrayLen ≠ none ⦄ reflectTypeLen t
    ⦃ fun n => some n = (t.bind Ty.arrayLen).map Int64.ofNat ⦄ := by
  vcgen [reflectTypeLen] <;> simp_all

end Go2Lean.Std
