package diff

import (
	"fmt"
	"log"
	"path/filepath"
	"strings"
	"testing"
)

type logPanicWriter struct{}

func (logPanicWriter) Write([]byte) (int, error) { panic("writer") }

// Even Fatal and Panic must first reach the writer. Its panic takes
// precedence over the logger's exit or its own panic message.
func TestLogWriterPanic(t *testing.T) {
	l := log.New(logPanicWriter{}, "", 0)
	for _, tc := range []struct {
		name string
		call func()
	}{
		{"Print", func() { l.Print("x") }},
		{"Printf", func() { l.Printf("%s", "x") }},
		{"Println", func() { l.Println("x") }},
		{"Fatal", func() { l.Fatal("x") }},
		{"Fatalf", func() { l.Fatalf("%s", "x") }},
		{"Fatalln", func() { l.Fatalln("x") }},
		{"Panic", func() { l.Panic("x") }},
		{"Panicf", func() { l.Panicf("%s", "x") }},
		{"Panicln", func() { l.Panicln("x") }},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer func() {
				if p := recover(); p != "writer" {
					t.Fatalf("recovered %v, want writer panic", p)
				}
			}()
			tc.call()
		})
	}
}

func TestLogOutput(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.LogInputs
open Go2Lean Go2Lean.Std Std.WP
set_option experimental.vcgen true

example (action : LogAction) (w : World) (e : GoError)
    (h : logAbortAt w.tick = some e) :
    (logOutput action).run w = .error e := by
  rw [logOutput_run, h]

example (w : World) (h : logAbortAt w.tick = none) :
    (logOutput .print).run w = .ok ((), {tick := w.tick + 1}) ∧
    (logOutput .fatal).run w = .error (.exit 1) ∧
    (logOutput .panic).run w = .error (.panic (logPanicAt w.tick)) := by
  rw [logOutput_run, logOutput_run, logOutput_run, h]
  exact ⟨rfl, rfl, rfl⟩

-- A successful output cannot mask a panic at the next call.
example (l : Logger) (ha : logAbortAt 0 = none) (hb : logAbortAt 1 = some (.panic "writer")) :
    (do
      loggerPrintResult l []
      logFatalResult [] : GoIO Unit).run {} = .error (.panic "writer") := by
  change Except.bind ((logOutput .print).run {tick := 0})
    (fun a => (logOutput .fatal).run a.2) = _
  rw [logOutput_run]
  simp only [ha]
  change (logOutput .fatal).run {tick := 1} = _
  rw [logOutput_run]
  simp only [hb]
`)
	for _, name := range []string{"Print", "Fatal", "Panic"} {
		post := "False"
		if name == "Print" {
			post = "True"
		}
		for _, suffix := range []string{"", "f", "ln"} {
			args := "[]"
			if suffix == "f" {
				args = "default []"
			}
			for _, call := range []string{"log" + name + suffix + "Result " + args, "logger" + name + suffix + "Result default " + args} {
				fmt.Fprintf(&src, `
example : %s = logOutput .%s := rfl
example : ⦃ fun _ => True ⦄ %s ⦃ fun _ _ => %s; fun _ => True ⦄ := by
  vcgen
  all_goals simp_all
`, call, strings.ToLower(name), call, post)
			}
		}
	}
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("logging outcomes: %v\n%s", err, out)
	}
}
