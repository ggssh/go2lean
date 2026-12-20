package diff

import (
	"fmt"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"testing"
)

// Include all Kind names, even those without a corresponding Reflect.Ty.
// For types, compare the three string methods on the supported domain only.
func TestReflectText(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.ReflectText
open Go2Lean Go2Lean.Std

def check (label : String) (call : GoM GoString) (want : Option GoString) : IO Unit := do
  match call, want with
  | .ok got, some expected =>
    unless got == expected do
      throw (IO.userError s!"{label}: got {repr got}, want {repr expected}")
  | .error (.panic _), none => pure ()
  | _, _ => throw (IO.userError s!"{label}: unexpected return or panic")

def main : IO Unit := do
`)
	kinds := make([]uint64, 28)
	for i := range kinds {
		kinds[i] = uint64(i)
	}
	if strconv.IntSize == 64 {
		// Kind has type uint, but the fallback formats int(k).
		kinds = append(kinds, 1<<63-1, 1<<63, 1<<63+1, 1<<64-1)
	}
	for _, k := range kinds {
		fmt.Fprintf(&src, "  check \"Kind(%d)\" (reflectKindString %d) (some %s)\n",
			k, k, stringValue(reflect.Kind(k).String()).leanLit)
	}
	for _, tc := range []struct {
		value any
		ty    string
	}{
		{nil, ""},
		{false, ".bool"}, {0, ".int"}, {int8(0), ".int8"}, {int16(0), ".int16"},
		{rune(0), ".int32"}, {int64(0), ".int64"}, {uint(0), ".uint"},
		{byte(0), ".uint8"}, {uint16(0), ".uint16"}, {uint32(0), ".uint32"},
		{uint64(0), ".uint64"}, {uintptr(0), ".uintptr"}, {float32(0), ".float32"},
		{float64(0), ".float64"}, {complex64(0), ".complex64"}, {complex128(0), ".complex128"},
		{"", ".string"}, {(*int)(nil), ".ptr .int"}, {[]byte(nil), ".slice .uint8"},
		{[0]rune{}, ".array 0 .int32"}, {[123]bool{}, ".array 123 .bool"},
		{map[string][]*int(nil), ".map .string (.slice (.ptr .int))"},
		{(*map[[3]byte][][10]rune)(nil), ".ptr (.map (.array 3 .uint8) (.slice (.array 10 .int32)))"},
	} {
		typ := reflect.TypeOf(tc.value)
		for _, op := range []struct {
			name string
			f    func(reflect.Type) string
		}{
			{"Name", reflect.Type.Name}, {"String", reflect.Type.String}, {"PkgPath", reflect.Type.PkgPath},
		} {
			arg, want := "none", "none"
			s, panicked := observeReflectText(op.f, typ)
			if !panicked {
				want = "(some " + stringValue(s).leanLit + ")"
			}
			if typ != nil {
				arg = "(some (" + tc.ty + "))"
			}
			fmt.Fprintf(&src, "  check \"%v.%s\" (reflectType%s %s) %s\n", typ, op.name, op.name, arg, want)
		}
	}
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("reflect text: %v\n%s", err, out)
	}
}

func observeReflectText(f func(reflect.Type) string, typ reflect.Type) (s string, panicked bool) {
	defer func() { panicked = recover() != nil }()
	return f(typ), false
}
