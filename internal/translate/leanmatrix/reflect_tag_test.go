package leanmatrix

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
	fixture "github.com/kitproj/go2lean/internal/translate/leanmatrix/testdata/reflecttag"
)

func TestReflectStructTag(t *testing.T) {
	t.Parallel()
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	model, err := translate.Dir(filepath.Join("testdata", "reflecttag"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(model.Gen)
	src.WriteString(`
open Go2Lean

def checkLookup (label : String) (call : GoM (GoString × Bool))
    (want : Option (GoString × Bool)) : IO Unit := do
  match call, want with
  | .ok (value, found), some (expected, expectedFound) =>
    unless value == expected && found == expectedFound do
      throw (IO.userError s!"{label}: got ({value.data}, {found}), want ({expected.data}, {expectedFound})")
  | .error (.panic _), none => pure ()
  | _, _ => throw (IO.userError s!"{label}: unexpected return or panic")

def checkGet (label : String) (call : GoM GoString) (want : Option GoString) : IO Unit :=
  checkLookup label (do pure (← call, true)) (want.map fun value => (value, true))
`)
	const batchSize = 40
	cases := 0
	literal := func(s string) string {
		return "(GoString.ofList " + strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ") + ")"
	}
	writeCheck := func(checker, label, call, want string) {
		if cases%batchSize == 0 {
			fmt.Fprintf(&src, "\ndef checkBatch%d : IO Unit := do\n", cases/batchSize)
		}
		cases++
		fmt.Fprintf(&src, "  %s %q (%s.%s) %s\n", checker, label, model.Namespace, call, want)
	}
	checkGet := func(label, call string, goCall func() string) {
		want := "none"
		if value, _, panicked := observeTagCall(func() (string, bool) { return goCall(), true }); !panicked {
			want = "(some " + literal(value) + ")"
		}
		writeCheck("checkGet", label, call, want)
	}
	checkLookup := func(label, call string, goCall func() (string, bool)) {
		want := "none"
		if value, found, panicked := observeTagCall(goCall); !panicked {
			want = fmt.Sprintf("(some (%s, %t))", literal(value), found)
		}
		writeCheck("checkLookup", label, call, want)
	}
	checkTag := func(tag, key string) {
		args := literal(tag) + " " + literal(key)
		checkGet(fmt.Sprintf("%q.Get(%q)", tag, key), "Get "+args,
			func() string { return reflect.StructTag(tag).Get(key) })
		checkLookup(fmt.Sprintf("%q.Lookup(%q)", tag, key), "Lookup "+args,
			func() (string, bool) { return reflect.StructTag(tag).Lookup(key) })
	}
	for _, tag := range []string{
		"", "   ", `:"empty name"`, `  x:"one" y:"two"`, `x:""x:"second"`,
		`x:"first"x:"second"`, `x:"first" y:"unterminated`, `x:"first" junk y:"two"`,
		`junk x:"after junk"`, `x: "space before quote"`, `x:"`, `x:"\`, `x:"unclosed`,
		`y:"escaped \" quote"x:"after quote"`, `y:"ends with \\"x:"after backslash"`,
		`y:"\q"x:"skipped invalid escape"`, `x:"\q" x:"ignored duplicate"`,
		`x:"\n\r\t\a\b\f\v\000\377\xff\u263a\U0001F600"`,
		`x:"\uD800"x:"ignored duplicate"`, `x:"\U00110000"`, `x:"\400"`,
		"x:\"line\nfeed\"y:\"two\"", "x:\"carriage\rreturn\x00\"",
		"x:\"\xff\xfe\"", "é:\"日本語\"\xff:\"raw name\"",
	} {
		for _, key := range []string{"x", "y", "", "z", "é", "\xff"} {
			checkTag(tag, key)
		}
	}
	// Check every name byte, including ASCII controls and single invalid UTF-8 bytes.
	for b := range 256 {
		key := string([]byte{byte(b)})
		tag := key + `:"one"x:"two"`
		checkTag(tag, key)
		checkTag(tag, "x")
	}
	tag := `json:"first"json:"second"`
	checkGet("Converted", "Converted "+literal(tag)+" "+literal("json"),
		func() string { return fixture.Converted(tag, "json") })
	for _, key := range []string{"json", "café", "skip", "missing", ""} {
		checkGet("Local "+key, "Local "+literal(key), func() string { return fixture.Local(key) })
		checkGet("Indirect "+key, "Indirect "+literal(key), func() string { return fixture.Indirect(key) })
		checkGet("NilReceiver "+key, "NilReceiver "+literal(key), func() string { return fixture.NilReceiver(key) })
		checkLookup("LookupIndirect "+key, "LookupIndirect "+literal(key),
			func() (string, bool) { return fixture.LookupIndirect(key) })
		checkLookup("LookupNilReceiver "+key, "LookupNilReceiver "+literal(key),
			func() (string, bool) { return fixture.LookupNilReceiver(key) })
	}
	for _, i := range []int{-1, 0, 1, 2} {
		checkGet(fmt.Sprintf("ReceiverOperand %d", i), fmt.Sprintf("ReceiverOperand (%d)", i),
			func() string { return fixture.ReceiverOperand(i) })
		checkGet(fmt.Sprintf("KeyOperand %d", i), fmt.Sprintf("KeyOperand (%d)", i),
			func() string { return fixture.KeyOperand(i) })
		checkLookup(fmt.Sprintf("LookupOperands %d", i), fmt.Sprintf("LookupOperands (%d)", i),
			func() (string, bool) { return fixture.LookupOperands(i) })
	}
	src.WriteString("\ndef main : IO Unit := do\n")
	for i := range (cases + batchSize - 1) / batchSize {
		fmt.Fprintf(&src, "  checkBatch%d\n", i)
	}
	file := filepath.Join(t.TempDir(), "ReflectTag.lean")
	if err := os.WriteFile(file, []byte(src.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("lake", "env", "lean", "--run", file)
	cmd.Dir = filepath.Join("..", "..", "..", "lean")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("reflect.StructTag.Get and Lookup: %v\n%s", err, out)
	}
}

func observeTagCall(call func() (string, bool)) (s string, found, panicked bool) {
	defer func() { panicked = recover() != nil }()
	s, found = call()
	return
}
