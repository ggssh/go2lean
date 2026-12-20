package diff

import (
	"fmt"
	"math"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestStrconvModel checks error text and the returned value together.
// A range error can precede bad syntax, and ParseInt("-5", 10, 1)
// succeeds because the unsigned parser first saturates to one.
func TestStrconvModel(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src, want strings.Builder
	src.WriteString(`import Go2Lean.StringsMore
open Go2Lean

def result {α : Type} [GoShow α] (x : GoM (α × Option Err)) : IO Unit := do
  let .ok (v, e) := x | throw (IO.userError "parse panic")
  IO.println s!"{goShow v} {(Err.textOf e).data.toList}"

def parse (bs : List UInt8) (b n : Int64) : IO Unit := do
  let s := GoString.ofBytes bs
  result (Std.strconvParseInt s b n)
  result (Std.strconvParseUint s b n)
  result (Std.strconvAtoi s)
  result (Std.strconvParseBool s)

def format (b : Int64) : IO Unit := do
  for x in [Std.strconvFormatInt Int64.minValue b, Std.strconvFormatUint 18446744073709551615 b] do
    match x with
    | .ok s => IO.println (goShow s)
    | .error (.panic msg) => IO.println msg
    | _ => throw (IO.userError "format exit")

def main : IO Unit := do
  IO.println (showResult goShow (Std.strconvItoa Int64.minValue))
  IO.println (showResult goShow (Std.strconvFormatBool true))
  IO.println (showResult goShow (Std.strconvFormatBool false))
`)
	minInt := int64(math.MinInt64)
	fmt.Fprintln(&want, strconv.Itoa(int(minInt)))
	fmt.Fprintln(&want, strconv.FormatBool(true))
	fmt.Fprintln(&want, strconv.FormatBool(false))
	bytes := func(s string) string { return strings.ReplaceAll(fmt.Sprint([]byte(s)), " ", ", ") }
	result := func(v any, err error) {
		msg := ""
		if err != nil {
			msg = err.Error()
		}
		fmt.Fprintln(&want, v, bytes(msg))
	}
	parse := func(s string, base, bits int) {
		fmt.Fprintf(&src, "  parse %s (%d) (%d)\n", bytes(s), base, bits)
		result(strconv.ParseInt(s, base, bits))
		result(strconv.ParseUint(s, base, bits))
		result(strconv.Atoi(s))
		result(strconv.ParseBool(s))
	}
	for _, s := range []string{"", "-", "+", "-0", "-1", "-5", "2", "1", "0", "-0b11", "0o7", "0x_FF", "0x", "0_1", "0x__1", "999x", "x999", "1_", "\xff", "true", "FALSE", "True", "False", "t", "f", "T", "F", "TRUE", "false", "TrUE"} {
		parse(s, 0, 1)
	}
	for _, s := range []string{"", "-", "1", "9223372036854775808", "-9223372036854775808", "18446744073709551615", "18446744073709551616", "18446744073709551616x"} {
		parse(s, 10, 64)
		parse(s, 1, -1)
		parse(s, 10, 65)
	}
	printFormat := func(f func() string) {
		defer func() {
			if r := recover(); r != nil {
				fmt.Fprintln(&want, r)
			}
		}()
		fmt.Fprintln(&want, f())
	}
	for base := 0; base <= 37; base++ {
		fmt.Fprintf(&src, "  format %d\n", base)
		printFormat(func() string { return strconv.FormatInt(math.MinInt64, base) })
		printFormat(func() string { return strconv.FormatUint(math.MaxUint64, base) })
	}
	got, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(got, "\n")
	expected := strings.Split(want.String(), "\n")
	if len(lines) != len(expected) {
		t.Fatalf("expected %d lines, got %d", len(expected), len(lines))
	}
	for i, line := range lines {
		if line != expected[i] {
			t.Errorf("line %d: Go %q Lean %q", i+1, expected[i], line)
		}
	}
}

// TestStrconvLiterals checks kernel reduction on the byte literals emitted
// by the translator, including the saturated value alongside ErrRange.
func TestStrconvLiterals(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	lit := func(s string) string { return stringValue(s).leanLit }
	src := fmt.Sprintf(`import Go2Lean.ParseLiteral
open Go2Lean Go2Lean.Strconv

example : parseInt %s 10 64 = (-42, none) := by simp only [go_simp]
example : parseUint %s 10 64 = (18446744073709551615, none) := by simp only [go_simp]
example : errorsAsF NumError true (atoi default).2 =
    some ⟨.ofString "Atoi", default, errSyntax⟩ := by simp only [go_simp]
example : (parseUint %s 10 8).1 = 255 := by simp only [go_simp]
example : errorsAsF NumError true (parseUint %s 10 8).2 =
    some ⟨.ofString "ParseUint", %s, errRange⟩ := by simp only [go_simp]
`, lit("-42"), lit("18446744073709551615"), lit("256"), lit("256"), lit("256"))
	if out, err := runLeanFile(lean, src, false); err != nil {
		t.Fatalf("literal conversions: %v\n%s", err, out)
	}
}
