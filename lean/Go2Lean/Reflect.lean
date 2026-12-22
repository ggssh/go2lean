/-
Type metadata and copied scalar values for reflect, Go 1.24.11 (#618, #791).

The translator evaluates the argument before supplying its dynamic type.
Only a nil interface gives none. A typed nil pointer, slice or map still
has a type. A tag must describe the Go type before lowering to Lean
(in particular int != int64 and byte = uint8). Composite descriptors have
valid array lengths and comparable map keys. Named struct and interface
descriptors can come from a concrete pointer. Inputs of unknown dynamic
type are rejected.

A scalar ValueOf copies its operand into a snapshot. Other supported types
carry metadata and have no scalar payload. Panic messages are diagnostic.
-/
import Go2Lean.Slices

open Std.WP

namespace Go2Lean.Reflect

/-- Underlying kinds of supported package-scope named scalar types. -/
inductive ScalarKind where
  | bool | int | int8 | int16 | int32 | int64
  | uint | uint8 | uint16 | uint32 | uint64 | uintptr
  | float32 | float64 | string
  deriving DecidableEq, Repr

def ScalarKind.kind : ScalarKind → UInt64
  | .bool => 1 | .int => 2 | .int8 => 3 | .int16 => 4 | .int32 => 5 | .int64 => 6
  | .uint => 7 | .uint8 => 8 | .uint16 => 9 | .uint32 => 10 | .uint64 => 11 | .uintptr => 12
  | .float32 => 13 | .float64 => 14 | .string => 24

theorem ScalarKind.kind_ne_zero (k : ScalarKind) : k.kind ≠ 0 := by
  cases k <;> decide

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
  | emptyInterface
  | namedScalar (pkgPath name text : GoString) (underlying : ScalarKind)
  | namedStruct (pkgPath name text : GoString)
  | namedInterface (pkgPath name text : GoString)
  deriving DecidableEq, Repr

/-- [Go Kind constants](https://github.com/golang/go/blob/go1.24.11/src/reflect/type.go#L268-L307).
Keep the unused numbers for chan and func reserved. -/
def Ty.kind : Ty → UInt64
  | .bool => ScalarKind.bool.kind | .int => ScalarKind.int.kind | .int8 => ScalarKind.int8.kind
  | .int16 => ScalarKind.int16.kind | .int32 => ScalarKind.int32.kind | .int64 => ScalarKind.int64.kind
  | .uint => ScalarKind.uint.kind | .uint8 => ScalarKind.uint8.kind | .uint16 => ScalarKind.uint16.kind
  | .uint32 => ScalarKind.uint32.kind | .uint64 => ScalarKind.uint64.kind
  | .uintptr => ScalarKind.uintptr.kind | .float32 => ScalarKind.float32.kind
  | .float64 => ScalarKind.float64.kind | .complex64 => 15 | .complex128 => 16
  | .array .. => 17 | .emptyInterface | .namedInterface .. => 20 | .map .. => 21
  | .ptr .. => 22 | .slice .. => 23 | .string => ScalarKind.string.kind | .namedStruct .. => 25
  | .namedScalar _ _ _ k => k.kind

def Ty.element : Ty → Option Ty
  | .ptr t | .slice t | .array _ t | .map _ t => some t
  | _ => none

def Ty.mapKey : Ty → Option Ty
  | .map k _ => some k
  | _ => none

def Ty.arrayLen : Ty → Option Nat
  | .array n _ => some n
  | _ => none

/-- Integer payloads already have the result widths of Go's Int and Uint.
The translator widens the original Go scalar, preserving its sign and value. -/
inductive Scalar where
  | bool (value : Bool)
  | int (value : Int64)
  | uint (value : UInt64)
  | string (value : GoString)
  deriving Repr

/-- The invalid zero Value has no dynamic type or payload. A metadata-only
Value has a type and no payload. Value equality is outside this model. -/
structure Value where
  ty : Option Ty := none
  scalar : Option Scalar := none
  deriving Inhabited, Repr

def Value.kind (v : Value) : UInt64 := (v.ty.map Ty.kind).getD 0

theorem kind_invalid_iff (v : Value) :
    (v.ty.map Ty.kind).getD 0 = 0 ↔ v.ty = none := by
  cases v with
  | mk t _ =>
    cases t with
    | none => simp
    | some t =>
      cases t
      case namedScalar => simp [Ty.kind, ScalarKind.kind_ne_zero]
      all_goals simp [Ty.kind, ScalarKind.kind]

def Value.bool? (v : Value) : Option Bool :=
  if v.kind = 1 then
    match v.scalar with
    | some (.bool x) => some x
    | _ => none
  else none

def Value.int? (v : Value) : Option Int64 :=
  if 2 ≤ v.kind ∧ v.kind ≤ 6 then
    match v.scalar with
    | some (.int x) => some x
    | _ => none
  else none

def Value.uint? (v : Value) : Option UInt64 :=
  if 7 ≤ v.kind ∧ v.kind ≤ 12 then
    match v.scalar with
    | some (.uint x) => some x
    | _ => none
  else none

end Go2Lean.Reflect

namespace Go2Lean.Std
open Go2Lean.Reflect

/-- Go [ValueOf](https://github.com/golang/go/blob/go1.24.11/src/reflect/value.go).
Status: exact for metadata observations. -/
def reflectValueOf (t : Option Ty) : GoM Value := pure { ty := t }

@[spec] theorem reflectValueOf_spec (t : Option Ty) :
    ⦃ True ⦄ reflectValueOf t ⦃ fun v => v = { ty := t } ⦄ := triple_pure rfl

/-- The scalar constructors take the operand's canonical type descriptor.
Their result does not retain a reference to the operand's storage. -/
def reflectValueOfBool (t : Ty) (x : Bool) : GoM Value := pure ⟨some t, some (.bool x)⟩

def reflectValueOfInt (t : Ty) (x : Int64) : GoM Value := pure ⟨some t, some (.int x)⟩

def reflectValueOfUint (t : Ty) (x : UInt64) : GoM Value := pure ⟨some t, some (.uint x)⟩

def reflectValueOfString (t : Ty) (x : GoString) : GoM Value := pure ⟨some t, some (.string x)⟩

@[spec] theorem reflectValueOfBool_spec (t : Ty) (x : Bool) :
    ⦃ True ⦄ reflectValueOfBool t x ⦃ fun v => v = ⟨some t, some (.bool x)⟩ ⦄ := triple_pure rfl

@[spec] theorem reflectValueOfInt_spec (t : Ty) (x : Int64) :
    ⦃ True ⦄ reflectValueOfInt t x ⦃ fun v => v = ⟨some t, some (.int x)⟩ ⦄ := triple_pure rfl

@[spec] theorem reflectValueOfUint_spec (t : Ty) (x : UInt64) :
    ⦃ True ⦄ reflectValueOfUint t x ⦃ fun v => v = ⟨some t, some (.uint x)⟩ ⦄ := triple_pure rfl

@[spec] theorem reflectValueOfString_spec (t : Ty) (x : GoString) :
    ⦃ True ⦄ reflectValueOfString t x ⦃ fun v => v = ⟨some t, some (.string x)⟩ ⦄ := triple_pure rfl

/-- On the admitted domain, the invalid Value and other kinds panic. A
metadata-only Value does not admit an observation of a matching payload. -/
def reflectValueBool (v : Value) : GoM Bool :=
  match v.bool? with
  | some x => pure x
  | none => throw (.panic "invalid reflect.Value.Bool")

def reflectValueInt (v : Value) : GoM Int64 :=
  match v.int? with
  | some x => pure x
  | none => throw (.panic "invalid reflect.Value.Int")

def reflectValueUint (v : Value) : GoM UInt64 :=
  match v.uint? with
  | some x => pure x
  | none => throw (.panic "invalid reflect.Value.Uint")

@[spec] theorem reflectValueBool_spec (v : Value) :
    ⦃ v.bool? ≠ none ⦄ reflectValueBool v ⦃ fun r => some r = v.bool? ⦄ := by
  vcgen [reflectValueBool] <;> simp_all

@[spec] theorem reflectValueInt_spec (v : Value) :
    ⦃ v.int? ≠ none ⦄ reflectValueInt v ⦃ fun r => some r = v.int? ⦄ := by
  vcgen [reflectValueInt] <;> simp_all

@[spec] theorem reflectValueUint_spec (v : Value) :
    ⦃ v.uint? ≠ none ⦄ reflectValueUint v ⦃ fun r => some r = v.uint? ⦄ := by
  vcgen [reflectValueUint] <;> simp_all

theorem reflectValueBool_panic (v : Value) (h : v.bool? = none) :
    reflectValueBool v = .error (.panic "invalid reflect.Value.Bool") := by
  simp only [reflectValueBool, h]
  rfl

theorem reflectValueInt_panic (v : Value) (h : v.int? = none) :
    reflectValueInt v = .error (.panic "invalid reflect.Value.Int") := by
  simp only [reflectValueInt, h]
  rfl

theorem reflectValueUint_panic (v : Value) (h : v.uint? = none) :
    reflectValueUint v = .error (.panic "invalid reflect.Value.Uint") := by
  simp only [reflectValueUint, h]
  rfl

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
