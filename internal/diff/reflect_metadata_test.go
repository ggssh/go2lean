package diff

import (
	"fmt"
	"reflect"
	"strings"
	"testing"
)

// reflectTyLit covers only unnamed composites of the supported predeclared
// types. A nil interface has no type, but a typed nil still has one.
func reflectTyLit(t reflect.Type) string {
	switch t.Kind() {
	case reflect.Pointer:
		return "(.ptr " + reflectTyLit(t.Elem()) + ")"
	case reflect.Slice:
		return "(.slice " + reflectTyLit(t.Elem()) + ")"
	case reflect.Array:
		return fmt.Sprintf("(.array %d %s)", t.Len(), reflectTyLit(t.Elem()))
	case reflect.Map:
		return fmt.Sprintf("(.map %s %s)", reflectTyLit(t.Key()), reflectTyLit(t.Elem()))
	default:
		return "." + t.Name()
	}
}

// The outer option records whether the operation panicked. Only the
// category of a panic is compared, since its message can depend on Go.
func reflectObservation(call func() any) string {
	var result any
	func() {
		defer func() { recover() }()
		result = call()
	}()
	switch v := result.(type) {
	case nil:
		return "none"
	case reflect.Kind:
		return fmt.Sprintf("(some %d)", v)
	case reflect.Type:
		return "(some (some " + reflectTyLit(v) + "))"
	case int:
		return fmt.Sprintf("(some %d)", v)
	}
	panic("unexpected metadata result")
}

func TestReflectMetadata(t *testing.T) {
	t.Parallel()
	lean := needLean(t)
	values := []any{
		nil, false, int(0), int8(0), int16(0), int32(0), int64(0),
		uint(0), uint8(0), uint16(0), uint32(0), uint64(0), uintptr(0),
		float32(0), float64(0), complex64(0), complex128(0), "",
		(*int)(nil), new(int), []byte(nil), []byte{}, [0]string{}, [16]byte{},
		map[string]int(nil), map[[2]byte][]*rune{}, (*[3][]uint64)(nil),
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.Reflect
open Go2Lean Std.WP
set_option experimental.vcgen true

-- The type of a valid value is the original dynamic type.
example (t : Reflect.Ty) :
    ⦃ True ⦄ (do
      let v ← Std.reflectValueOf (some t)
      Std.reflectValueType v : GoM _)
    ⦃ fun out => out = some t ⦄ := by
  vcgen
  all_goals simp_all

example (t : Option Reflect.Ty) :
    ⦃ True ⦄ (do
      let v ← Std.reflectValueOf t
      Std.reflectValueIsValid v : GoM _)
    ⦃ fun b => b = t.isSome ⦄ := by
  vcgen
  all_goals simp_all

-- Unnamed nested types retain the array length and element kind.
example (n : Nat) (elem : Reflect.Ty) :
    ⦃ True ⦄ (do
      let t ← Std.reflectTypeOf (some (.map (.array n .uint8) elem))
      let k ← Std.reflectTypeKey t
      let length ← Std.reflectTypeLen k
      let v ← Std.reflectTypeElem t
      let kind ← Std.reflectTypeKind v
      return (length, kind) : GoM _)
    ⦃ fun out => out = (Int64.ofNat n, elem.kind) ⦄ := by
  vcgen
  all_goals simp_all [Reflect.Ty.mapKey, Reflect.Ty.arrayLen, Reflect.Ty.element]

def observe {α : Type} [DecidableEq α] (i : Nat) (op : String)
    (got : GoM α) (want : Option α) : IO Unit := do
  match got, want with
  | .ok x, some y => if x = y then return
  | .error (.panic _), none => return
  | _, _ => pure ()
  throw (IO.userError s!"case {i} {op}")

def check (i : Nat) (t : Option Reflect.Ty) (valid : Bool) (kind : UInt64)
    (vt : Option (Option Reflect.Ty)) (tk : Option UInt64)
    (elem key : Option (Option Reflect.Ty)) (len : Option Int64) : IO Unit := do
  let .ok v := Std.reflectValueOf t | throw (IO.userError s!"case {i} ValueOf")
  observe i "TypeOf" (Std.reflectTypeOf t) (some t)
  observe i "Value.IsValid" (Std.reflectValueIsValid v) (some valid)
  observe i "Value.Kind" (Std.reflectValueKind v) (some kind)
  observe i "Value.Type" (Std.reflectValueType v) vt
  observe i "Type.Kind" (Std.reflectTypeKind t) tk
  observe i "Type.Elem" (Std.reflectTypeElem t) elem
  observe i "Type.Key" (Std.reflectTypeKey t) key
  observe i "Type.Len" (Std.reflectTypeLen t) len

def main : IO Unit := do
`)
	for i, x := range values {
		v, typ := reflect.ValueOf(x), reflect.TypeOf(x)
		lit := "none"
		if typ != nil {
			lit = "(some " + reflectTyLit(typ) + ")"
		}
		fmt.Fprintf(&src, "  check %d %s %t %d %s %s %s %s %s\n", i, lit, v.IsValid(), v.Kind(),
			reflectObservation(func() any { return v.Type() }),
			reflectObservation(func() any { return typ.Kind() }),
			reflectObservation(func() any { return typ.Elem() }),
			reflectObservation(func() any { return typ.Key() }),
			reflectObservation(func() any { return typ.Len() }))
	}
	if _, _, err := runLean(lean, src.String()); err != nil {
		t.Fatal(err)
	}
}
