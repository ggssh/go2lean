package diff

import (
	"fmt"
	"math"
	"math/rand"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestRegexpByteSearch compares whole matches, capture rows and nested
// rows directly, before translation. Preserve empty rows and empty slots.
// Only the distinction between a nil slice and [] is erased.
func TestRegexpByteSearch(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(`import Go2Lean.RegexpBytes
open Go2Lean Go2Lean.Std Std.WP
set_option experimental.vcgen true

example (b : Slice UInt8) : ⦃ True ⦄ regexpFindAll none b 0 ⦃ fun xs => xs.size = 0 ⦄ := by
  vcgen
  all_goals simp_all

example (r : Regexp) (b : Slice UInt8) : ⦃ True ⦄ regexpFind (some r) b
    ⦃ fun out => out.size ≤ b.size ⦄ := by
  vcgen
  all_goals first | (rename_i h; exact h.1) | simp

def bytesOf (bs : Slice UInt8) : List UInt8 := bs.data.toList
def rowOf (row : Slice (Slice UInt8)) : List (List UInt8) := row.data.toList.map bytesOf

def check (p s : GoString) (limits : List Int64) : IO Unit := do
  let .ok re := regexpMustCompile p | throw (IO.userError "compile failed")
  let b := s.toSlice
  let .ok first := regexpFind re b | throw (IO.userError "Find panicked")
  let .ok captures := regexpFindSubmatch re b | throw (IO.userError "FindSubmatch panicked")
  IO.println (bytesOf first)
  IO.println (rowOf captures)
  for n in limits do
    let .ok ms := regexpFindAll re b n | throw (IO.userError "FindAll panicked")
    let .ok rows := regexpFindAllSubmatch re b n | throw (IO.userError "FindAllSubmatch panicked")
    IO.println (rowOf ms)
    IO.println (rows.data.toList.map rowOf)

def receiver {α : Type} (m : GoM (Slice α)) : IO Unit := do
  match m with
  | .ok xs => IO.println xs.size
  | .error (.panic _) => IO.println "panic"
  | .error _ => throw (IO.userError "unexpected exit")

def main : IO Unit := do
  let b : Slice UInt8 := .ofList [97]
  receiver (regexpFind none b)
  receiver (regexpFindSubmatch none b)
  for n in ([-1, 0, 1] : List Int64) do
    receiver (regexpFindAll none b n)
    receiver (regexpFindAllSubmatch none b n)
`)
	var want, labels []string
	add := func(label string, value any) {
		labels = append(labels, label)
		want = append(want, strings.ReplaceAll(fmt.Sprint(value), " ", ", "))
	}
	// Go skips the nil receiver dereference for a zero match limit.
	nilCase := func(label string, f func() int) {
		defer func() {
			if recover() != nil {
				add(label, "panic")
			}
		}()
		add(label, f())
	}
	var nilRe *regexp.Regexp
	a := []byte("a")
	nilCase("nil.Find", func() int { return len(nilRe.Find(a)) })
	nilCase("nil.FindSubmatch", func() int { return len(nilRe.FindSubmatch(a)) })
	for _, n := range []int{-1, 0, 1} {
		nilCase(fmt.Sprintf("nil.FindAll n=%d", n), func() int { return len(nilRe.FindAll(a, n)) })
		nilCase(fmt.Sprintf("nil.FindAllSubmatch n=%d", n), func() int { return len(nilRe.FindAllSubmatch(a, n)) })
	}
	rng := rand.New(rand.NewSource(541))
	limits := []int{math.MinInt64, -1, 0, 1, 2, math.MaxInt64}
	fmt.Fprintf(&src, "  let limits : List Int64 := %s\n", strings.ReplaceAll(fmt.Sprint(limits), " ", ", "))
	for _, p := range []string{
		"", "a*", "(a)?(b*)", "(a)|(b)", "^(.)", "(é|.)", "a+?", "((a)b)?()",
		"(?P<num>[0-9]+)", "\\x{FFFD}", "^|$",
	} {
		re := regexp.MustCompile(p)
		inputs := [][]byte{
			nil, {}, []byte("aaab"), []byte("éa\xffb"), []byte("0a12"),
			[]byte("a\x00a"), []byte("ab\nb"), {0xed, 0xa0, 0x80},
		}
		for range 2 {
			b := make([]byte, 1+rng.Intn(12))
			rng.Read(b)
			inputs = append(inputs, b)
		}
		for _, b := range inputs {
			fmt.Fprintf(&src, "  check %s %s limits\n", stringValue(p).leanLit, stringValue(string(b)).leanLit)
			label := fmt.Sprintf("%q on %q", p, b)
			add(label+" Find", re.Find(b))
			add(label+" FindSubmatch", re.FindSubmatch(b))
			for _, n := range limits {
				add(fmt.Sprintf("%s FindAll n=%d", label, n), re.FindAll(b, n))
				add(fmt.Sprintf("%s FindAllSubmatch n=%d", label, n), re.FindAllSubmatch(b, n))
			}
		}
	}
	out, err := runLeanFile(lean, src.String(), true)
	if err != nil {
		t.Fatal(err)
	}
	got := strings.Split(strings.TrimSpace(out), "\n")
	if len(got) != len(want) {
		t.Fatalf("got %d observations, want %d: %.500s", len(got), len(want), out)
	}
	for i, w := range want {
		if got[i] != w {
			t.Errorf("%s: Go %s, Lean %s", labels[i], w, got[i])
		}
	}
}
