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

func TestReflectStructTagGet(t *testing.T) {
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

def check (label : String) (call : GoM GoString) (want : Option GoString) : IO Unit := do
  match call, want with
  | .ok got, some expected =>
    unless got == expected do
      throw (IO.userError s!"{label}: got {got.data}, want {expected.data}")
  | .error (.panic _), none => pure ()
  | _, _ => throw (IO.userError s!"{label}: unexpected return or panic")
`)
	const batchSize = 40
	cases := 0
	literal := func(s string) string {
		return "(GoString.ofList " + strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ") + ")"
	}
	check := func(label, call string, goCall func() string) {
		if cases%batchSize == 0 {
			fmt.Fprintf(&src, "\ndef checkBatch%d : IO Unit := do\n", cases/batchSize)
		}
		cases++
		want := "none"
		if value, panicked := observeTagCall(goCall); !panicked {
			want = "(some " + literal(value) + ")"
		}
		fmt.Fprintf(&src, "  check %q (%s.%s) %s\n", label, model.Namespace, call, want)
	}
	get := func(tag, key string) {
		check(fmt.Sprintf("%q.Get(%q)", tag, key), "Get "+literal(tag)+" "+literal(key),
			func() string { return reflect.StructTag(tag).Get(key) })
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
			get(tag, key)
		}
	}
	// Check every name byte, including ASCII controls and single invalid UTF-8 bytes.
	for b := range 256 {
		key := string([]byte{byte(b)})
		tag := key + `:"one"x:"two"`
		get(tag, key)
		get(tag, "x")
	}
	tag := `json:"first"json:"second"`
	check("Converted", "Converted "+literal(tag)+" "+literal("json"),
		func() string { return fixture.Converted(tag, "json") })
	for _, key := range []string{"json", "café", "skip", "missing", ""} {
		check("Local "+key, "Local "+literal(key), func() string { return fixture.Local(key) })
		check("Indirect "+key, "Indirect "+literal(key), func() string { return fixture.Indirect(key) })
		check("NilReceiver "+key, "NilReceiver "+literal(key), func() string { return fixture.NilReceiver(key) })
	}
	for _, i := range []int{-1, 0, 1, 2} {
		check(fmt.Sprintf("ReceiverOperand %d", i), fmt.Sprintf("ReceiverOperand (%d)", i),
			func() string { return fixture.ReceiverOperand(i) })
		check(fmt.Sprintf("KeyOperand %d", i), fmt.Sprintf("KeyOperand (%d)", i),
			func() string { return fixture.KeyOperand(i) })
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
		t.Fatalf("reflect.StructTag.Get: %v\n%s", err, out)
	}
}

func observeTagCall(call func() string) (s string, panicked bool) {
	defer func() { panicked = recover() != nil }()
	return call(), false
}
