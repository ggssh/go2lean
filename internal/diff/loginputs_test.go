package diff

import (
	"flag"
	"fmt"
	"io"
	"log"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

// TestLogInputs supplies Go's observed values to the opaque inputs. The
// package getters and the methods must each consume a separate tick.
func TestLogInputs(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.LogInputs
open Go2Lean

example (l : Logger) (w : World) :
    (show GoIO _ from do
      let a ← Std.loggerFlags l
      let b ← Std.logFlags
      let c ← Std.loggerPrefix l
      let d ← Std.logPrefix
      let e ← Std.loggerWriter l
      let f ← Std.logWriter
      let n ← Std.flagNFlag
      return (a, b, c, d, e, f, n)).run w =
    .ok (((loggerFlagsAt w.tick).toInt64, (loggerFlagsAt (w.tick + 1)).toInt64,
          loggerPrefixAt (w.tick + 2), loggerPrefixAt (w.tick + 3),
          loggerWriterAt (w.tick + 4), loggerWriterAt (w.tick + 5),
          (flagNamesAt (w.tick + 6)).len), {tick := w.tick + 7}) := rfl
`)
	l := log.New(io.Discard, "", 0)
	for _, v := range []int64{0, 1, -1, 1<<31 - 1, 1 << 31, 1<<32 + 13} {
		l.SetFlags(int(v))
		fmt.Fprintf(&src, `
example (l : Logger) (h : loggerFlagsAt 0 = Int32.ofInt (%d)) :
    (Std.loggerFlags l).run {} = .ok ((%d : Int64), {tick := 1}) := by
  rw [Std.loggerFlags_run]
  simp only [h]
  rfl
`, int(v), l.Flags())
	}
	fs := flag.NewFlagSet("example", flag.ContinueOnError)
	fs.Bool("verbose", false, "")
	fs.String("path", "", "")
	if err := fs.Parse([]string{"-verbose", "-verbose", "arg", "arg"}); err != nil {
		t.Fatal(err)
	}
	var names []string
	fs.Visit(func(f *flag.Flag) { names = append(names, "GoString.ofString "+strconv.Quote(f.Name)) })
	fmt.Fprintf(&src, `
example (h : flagNamesAt 0 = Slice.ofList [%s]) :
    Std.flagNFlag.run {} = .ok (%d, {tick := 1}) := by
  rw [Std.flagNFlag_run]
  simp only [h]
  rfl
`, strings.Join(names, ", "), fs.NFlag())
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("logger and flag inputs: %v\n%s", err, out)
	}
}
