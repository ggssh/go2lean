package main

import (
	"bytes"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestSplitTarget(t *testing.T) {
	t.Chdir("testdata/refute")
	for _, tc := range []struct{ in, dir, name, err string }{
		{"./ranges.Mid", "./ranges", "Mid", ""},
		{"ranges.Span.Len", "ranges", "Span.Len", ""},
		{"../refute/argo.ParseStringToDuration", "../refute/argo", "ParseStringToDuration", ""},
		{"./ranges", "", "", "write the package directory and the function"},
		{"./ranges.", "", "", "write the package directory and the function"},
		{"./nodir.F", "", "", "./nodir is not a directory"},
	} {
		dir, name, err := splitTarget(tc.in)
		if tc.err != "" {
			if err == nil || !strings.Contains(err.Error(), tc.err) {
				t.Errorf("splitTarget(%q): error %v, want %q", tc.in, err, tc.err)
			}
			continue
		}
		if err != nil || dir != tc.dir || name != tc.name {
			t.Errorf("splitTarget(%q) = %q, %q, %v", tc.in, dir, name, err)
		}
	}
	// The name of the package in the current directory.
	t.Chdir("ranges")
	if dir, name, err := splitTarget("ranges.Mid"); err != nil || dir != "." || name != "Mid" {
		t.Errorf("splitTarget(ranges.Mid) in ranges = %q, %q, %v", dir, name, err)
	}
}

// TestRefute runs go2lean refute (issue #115) on the module in
// testdata/refute: contracts that are false for some inputs (ranges), and a
// copy of ParseStringToDuration of argo-workflows, whose contract the
// Argo study refuted by hand.
func TestRefute(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	if err := copyDir(filepath.Join(repo, "cmd", "go2lean", "testdata", "refute"), mod); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, int) {
		t.Helper()
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	// Use this copy of the library in place of the one on GitHub.
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}

	// A refutation must not decide with a model whose compiled value is not
	// Go's (issues #144, #145): the output must not say that the contract
	// is false, or that it holds.
	undecided := []string{"is false for this input", "holds for this input", "Lean proved"}
	for _, tc := range []struct {
		name string
		args []string
		code int
		want []string
		deny []string
	}{
		{"refuted", []string{"./ranges.Mid", "9223372036854775807", "9223372036854775807"}, 0, []string{
			"Mid(9223372036854775807, 9223372036854775807)\n  Lean: -1\n  Go:   -1\n",
			"The contract of Mid is false for this input: Lean proved Mid.refuted : ¬ Mid.spec, by decide.",
			"Axioms of the proof: ", // decide: at most the axioms of Lean's logic
		}, []string{"native_decide", "ofReduceBool"}},
		{"not a counterexample", []string{"./ranges.Mid", "1", "3"}, 1, []string{
			"Lean: 2\n  Go:   2\n", "The contract of Mid holds for this input: it is not a counterexample.",
		}, nil},
		{"requires", []string{"./ranges.Mid", "3", "1"}, 1, []string{
			"The input does not meet the requires lines of Mid: it is not a counterexample.",
		}, nil},
		{"panic", []string{"./ranges.Name", "Level(7)"}, 0, []string{
			"Lean: panic: index out of range\n",
			"Go:   panic: runtime error: index out of range [7] with length 3\n",
			"Lean proved Name.refuted : ¬ Name.spec, by decide.",
		}, nil},
		{"may_panic", []string{"./ranges.Last", "[]int{}"}, 1, []string{
			"The model panics, and the contract permits it (//lean:may_panic): the input is not a counterexample.",
		}, nil},
		{"may_panic, refuted", []string{"./ranges.Last", "[]int{1, -4}"}, 0, []string{
			"Lean proved Last.refuted : ¬ Last.spec, by decide.",
		}, nil},
		{"method and struct", []string{"./ranges.Span.Len", `Span{Lo: 5, Hi: 2, Name: "x"}`}, 0, []string{
			`Span.Len({5 2 "x"})`, "Lean: -3\n", "Lean proved Span.Len.refuted : ¬ Span.Len.spec, by decide.",
		}, nil},
		{"map and variadic", []string{"./ranges.Total", `map[string]int{"a": -1}`, `"a"`, `"b"`}, 0, []string{
			`Total(map["a":-1], ["a" "b"])`, "Lean: -1\n",
			// The kernel cannot run the loop, so decide fails.
			"by native_decide (it trusts the Lean compiler).",
			"Total.refuted._native.native_decide.ax_",
		}, nil},
		// Issue #144: time.ParseDuration is opaque; its compiled code gives 0.
		{"opaque model", []string{"./opaques.Nanos", `"1h"`}, 1, []string{
			"Lean: 0 (model only: the compiled model reaches parseDurationError, parseDurationValue)\n",
			"Go:   3600000000000\n",
			"Cannot decide: the model reaches parseDurationError, parseDurationValue, whose value the model does not know",
		}, undecided},
		{"opaque model, the other contract", []string{"./opaques.NanosZero", `"1h"`}, 1, []string{
			"Cannot decide: the model reaches parseDurationError, parseDurationValue",
		}, undecided},
		{"trusted function", []string{"./opaques.Twice", `"5"`}, 1, []string{
			"Cannot decide: the model reaches Digit,",
		}, undecided},
		{"order of a map", []string{"./opaques.Keys", `map[string]int{"a": 1}`}, 1, []string{
			"Cannot decide: the model reaches GoMap.order,",
		}, undecided},
		// The first key of a range over a map depends on the order, which Go
		// picks at random: the compiled model's answer is not a refutation.
		{"first key of a map", []string{"./opaques.First", `map[int]int{1: 10, 2: 20, 3: 30}`}, 1, []string{
			"Cannot decide: the model reaches GoMap.order,",
		}, undecided},
		// The branch with the opaque model does not run: decide proves it.
		{"opaque model not reached", []string{"./opaques.Short", `"ab"`}, 0, []string{
			"Lean: 2\n", "Lean proved Short.refuted : ¬ Short.spec, by decide.",
		}, []string{"model only"}},
		{"opaque model reached", []string{"./opaques.Short", `"abcdefg"`}, 1, []string{
			"Cannot decide: the model reaches parseDurationError, parseDurationValue",
		}, undecided},
		// Issue #145: int32(f) out of range is a value that the model does
		// not know (amd64 gives MinInt32, and the model gave -694967296).
		{"float out of range", []string{"./opaques.F32b", "3.6e9"}, 1, []string{
			"Lean: -2147483648 (model only: the compiled model reaches floatOutInt32)\n",
			"Cannot decide: the model reaches floatOutInt32,",
		}, undecided},
		{"float out of range, 1e19", []string{"./opaques.F32b", "1e19"}, 1, []string{
			"Cannot decide: the model reaches floatOutInt32,",
		}, undecided},
		{"float in range", []string{"./opaques.F32b", "-694967296.5"}, 0, []string{
			"Lean: -694967296\n", "Lean proved F32b.refuted : ¬ F32b.spec, by decide.",
		}, nil},
		{"float to int8 in range", []string{"./opaques.Trunc8", "3.9"}, 0, []string{
			"Lean: 3\n", "Lean proved Trunc8.refuted : ¬ Trunc8.spec, by decide.",
		}, nil},
		{"float to int8 out of range", []string{"./opaques.Trunc8", "259.5"}, 1, []string{
			"Cannot decide: the model reaches floatOutInt8,",
		}, undecided},
		// Issue #337: Lean has one NaN, so two observations of NaNs that Go
		// keeps apart (by sign or payload) are inputs with new ticks, and the
		// model does not decide them. A non-NaN is exact.
		{"NaN bits", []string{"./opaques.NaNBits", "-1.0"}, 1, []string{
			"Cannot decide: the model reaches nanBits64,",
		}, undecided},
		{"NaN sign", []string{"./opaques.NaNSign", "-1.0"}, 1, []string{
			"Cannot decide: the model reaches nanBits64,",
		}, undecided},
		{"Copysign into a NaN", []string{"./opaques.Negated", "-1.0"}, 1, []string{
			"Cannot decide: the model reaches nanBits64,",
		}, undecided},
		{"bits of numbers", []string{"./opaques.SameBits", "1.5", "2.5"}, 0, []string{
			"Lean proved SameBits.refuted : ¬ SameBits.spec, by decide.",
		}, nil},
		// Issue #146: a struct with a String method is printed by its fields
		// in Go too; a float is echoed as written; -- ends the flags.
		{"String method", []string{"./shown.Make", "5"}, 0, []string{"Lean: {5 1}\n  Go:   {5 1}\n", "Lean proved Make.refuted"}, []string{"different results"}},
		{"float argument", []string{"./shown.Neg", "--", "-1.5"}, 0, []string{"Neg(-1.5)\n", "Lean proved Neg.refuted"}, nil},
		{"nil pointer field", []string{"./shown.Sum", "Node{V: 4}"}, 0, []string{"Sum({4 <nil>})", "Lean: 4\n  Go:   4\n", "Lean proved Sum.refuted"}, nil},
		{"pointer field", []string{"./shown.Sum", "Node{V: 4, Next: &Node{V: 5}}"}, 0, []string{"Lean: 9\n  Go:   9\n", "Lean proved Sum.refuted"}, nil},
		{"exists, refuted", []string{"./shown.Positive", "[]int{-1}"}, 0, []string{"Lean proved Positive.refuted"}, nil},
		{"exists, holds", []string{"./shown.Positive", "[]int{-1, 2}"}, 1, []string{"holds for this input"}, nil},
		{"forall, refuted", []string{"./shown.AllPositive", "[]int{1, -1}"}, 0, []string{"Lean proved AllPositive.refuted"}, nil},
		{"bad literal", []string{"./ranges.Mid", "1", "x"}, 1, []string{"go2lean refute: x: undefined: x"}, nil},
		{"bad type", []string{"./ranges.Name", "-1"}, 1, []string{"go2lean refute: -1: -1 overflows uint8"}, nil},
		{"string without quotes", []string{"./argo.ParseStringToDuration", "10"}, 1, []string{
			"10 has type untyped int, not string (a string literal has quotes",
		}, nil},
		{"arguments", []string{"./ranges.Mid", "1"}, 1, []string{"Mid takes 2 arguments (int, int), and the command has 1"}, nil},
		{"no function", []string{"./ranges.Nope"}, 1, []string{"package ranges has no function Nope", "Span.Len"}, nil},
		{"argo", []string{"./argo.ParseStringToDuration", `"9223372037"`}, 0, []string{
			"Lean: (-9223372036709551616, <nil>)\n  Go:   (-9223372036709551616, <nil>)\n",
			"Lean proved ParseStringToDuration.refuted : ¬ ParseStringToDuration.spec, by decide.",
		}, nil},
		{"argo, 10 s", []string{"./argo.ParseStringToDuration", `"10"`}, 1, []string{"(10000000000, <nil>)", "it is not a counterexample"}, nil},
		{"argo, requires", []string{"./argo.ParseStringToDuration", `"1h"`}, 1, []string{"does not meet the requires lines"}, nil},
	} {
		out, code := go2lean(append([]string{"refute"}, tc.args...)...)
		if code != tc.code {
			t.Errorf("%s: refute %v = %d, want %d:\n%s", tc.name, tc.args, code, tc.code, out)
			continue
		}
		for _, w := range tc.want {
			if !strings.Contains(out, w) {
				t.Errorf("%s: refute %v: no %q in:\n%s", tc.name, tc.args, w, out)
			}
		}
		for _, d := range tc.deny {
			if strings.Contains(out, d) {
				t.Errorf("%s: refute %v: %q in:\n%s", tc.name, tc.args, d, out)
			}
		}
	}

	// -keep writes the theorem next to the Go code; Lean checks it.
	out, code := go2lean("refute", "-keep", "./argo.ParseStringToDuration", `"9223372037"`)
	if code != 0 || !strings.Contains(out, "Wrote argo/argo_refute.lean; check it with lake env lean argo/argo_refute.lean") {
		t.Fatalf("refute -keep = %d:\n%s", code, out)
	}
	thm := readFile(t, "argo/argo_refute.lean")
	for _, w := range []string{
		"go2lean refute: the contract of ParseStringToDuration is false for ParseStringToDuration(\"9223372037\").",
		"\nimport argo.argo_gen\n", "\nnamespace argo\n",
		"theorem ParseStringToDuration.refuted : ¬ ParseStringToDuration.spec := fun h =>\n  GoM.not_triple (h (GoString.ofList [57, 50, 50, 51, 51, 55, 50, 48, 51, 55])) (by decide) (by decide)\n",
		"\nAxioms: ", "\n#print axioms ParseStringToDuration.refuted\n",
	} {
		if !strings.Contains(thm, w) {
			t.Errorf("argo_refute.lean has no %q:\n%s", w, thm)
		}
	}
	cmd := exec.Command("lake", "env", "lean", "argo/argo_refute.lean")
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("lake env lean argo/argo_refute.lean: %v\n%s", err, b)
	}
}

// TestRefuteHeap runs go2lean refute with pointer arguments (issue #327), on
// the package of nodes of internal/diff/testdata/heapin: a counter, a list and
// a tree. The heap that the call starts from is made from the arguments:
// &T{...} makes a node, and -cell names one, so that two pointers are one
// node.
func TestRefuteHeap(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("lake is not installed")
	}
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	if err := writeFile(filepath.Join(mod, "go.mod"), "module example.com/refute\n\ngo 1.24\n"); err != nil {
		t.Fatal(err)
	}
	if err := copyDir(filepath.Join(repo, "internal", "diff", "testdata", "heapin"), filepath.Join(mod, "heapin")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(mod)
	go2lean := func(args ...string) (string, int) {
		t.Helper()
		var out bytes.Buffer
		code := run(args, &out, &out)
		return out.String(), code
	}
	if out, code := go2lean("init"); code != 0 {
		t.Fatalf("init: %s", out)
	}
	lf := regexp.MustCompile(`(?m)^git = .*\nrev = .*\nsubDir = .*$`).
		ReplaceAllString(readFile(t, "lakefile.toml"), `path = "`+filepath.Join(repo, "lean")+`"`)
	if err := writeFile("lakefile.toml", lf); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name string
		args []string
		code int
		want []string
		deny []string
	}{
		// A counter at the largest int: N wraps, and the contract is false.
		{"counter", []string{"./heapin.Bump", "&Counter{N: 9223372036854775807}"}, 0, []string{
			`Bump(Counter#0{9223372036854775807 "" []})`,
			"Lean: () | Counter#0{-9223372036854775808  [9223372036854775807]}\n",
			"Go:   () | Counter#0{-9223372036854775808  [9223372036854775807]}\n",
			"Lean proved Bump.refuted : ¬ Bump.spec, by decide.",
		}, []string{"different results"}},
		{"counter holds", []string{"./heapin.Bump", "&Counter{N: 3}"}, 1, []string{
			"The contract of Bump holds for this input: it is not a counterexample.",
		}, nil},
		{"nil pointer", []string{"./heapin.Bump", "nil"}, 1, []string{
			"The input does not meet the requires lines of Bump",
		}, nil},
		{"nil pointer panics", []string{"./heapin.Get", "nil"}, 0, []string{
			"Lean: panic: invalid memory address or nil pointer dereference\n", "Lean proved Get.refuted : ¬ Get.spec, by decide.",
		}, nil},
		// Two pointers to one counter: a.N and b.N change by 11 together.
		{"alias", []string{"-cell", "c=&Counter{N: 5}", "./heapin.Add2", "c", "c"}, 0, []string{
			`Add2(Counter#0{5 "" []}, Counter#0)`,
			"Lean: () | Counter#0{16  []} Counter#0\n",
			"Lean proved Add2.refuted : ¬ Add2.spec, by decide.",
		}, nil},
		{"no alias", []string{"./heapin.Add2", "&Counter{N: 5}", "&Counter{N: 7}"}, 1, []string{
			`Add2(Counter#0{5 "" []}, Counter#1{7 "" []})`,
			"The contract of Add2 holds for this input: it is not a counterexample.",
		}, nil},
		// The two children of a tree are one node.
		{"shared subtree", []string{"-cell", "s=&Tree{Key: 2}", "./heapin.Mirror", "&Tree{Key: 1, Left: s, Right: s}"}, 0, []string{
			"Mirror(Tree#0{1 Tree#1{2 nil nil} Tree#1})",
			"Lean proved Mirror.refuted : ¬ Mirror.spec, by decide.",
		}, nil},
		{"two subtrees", []string{"./heapin.Mirror", "&Tree{Key: 1, Left: &Tree{Key: 2}, Right: &Tree{Key: 3}}"}, 1, []string{
			"Lean: () | Tree#0{1 Tree#1{3 nil nil} Tree#2{2 nil nil}}\n",
			"The contract of Mirror holds for this input",
		}, nil},
		{"nil children", []string{"./heapin.Mirror", "&Tree{Key: 1}"}, 0, []string{
			"Lean proved Mirror.refuted : ¬ Mirror.spec, by decide.",
		}, nil},
		// A list that another list shares the tail of; a pointer result.
		{"shared tail", []string{"-cell", "t=&Node{Val: 3}", "-cell", "a=&Node{Val: 1, Next: t}", "./heapin.Cons", "a", "7"}, 1, []string{
			"Cons(Node#0{1 \"\" Node#1{3 \"\" nil}}, 7)",
			"Lean: Node#2{7  Node#0} | Node#0{1  Node#1{3  nil}}\n",
			"The contract of Cons holds for this input",
		}, nil},
		// What is rejected, with the reason.
		{"cell that is not declared", []string{"./heapin.Add2", "c", "c"}, 1, []string{"undefined: c"}, nil},
		{"cell that points forward", []string{"-cell", "a=&Node{Next: b}", "-cell", "b=&Node{}", "./heapin.Len", "a"}, 1, []string{"-cell a: ", "undefined: b"}, nil},
		{"cell twice", []string{"-cell", "a=&Node{}", "-cell", "a=&Node{}", "./heapin.Len", "a"}, 1, []string{"-cell a is declared twice"}, nil},
		{"cell of a type of the wrong kind", []string{"-cell", "a=&Node{}", "./heapin.Bump", "a"}, 1, []string{"a points to a Node, not a Counter"}, nil},
		{"cell not a pointer literal", []string{"-cell", "a=nil", "./heapin.Len", "a"}, 1, []string{"-cell a: nil is not &T{...} with T a //lean:heap type"}, nil},
		{"type that the test cannot make", []string{"./heapin.Peek", "&Fixed{}"}, 1, []string{
			"go2lean refute cannot make a node for parameter f of Peek: the field Pair of Fixed is [2]*Node",
		}, nil},
		// A register whose slice of pointers holds one node twice: the slice
		// keeps the identity, so Twice is true and its contract is false.
		{"slice with a node twice", []string{"-cell", "n=&Node{Val: 4}", "./heapin.Twice", "&Reg{Items: []*Node{n, n}}"}, 0, []string{
			"Lean proved Twice.refuted : ¬ Twice.spec",
		}, nil},
		{"slice with two nodes", []string{"./heapin.Twice", "&Reg{Items: []*Node{&Node{Val: 4}, &Node{Val: 4}}}"}, 1, []string{
			"The contract of Twice holds for this input",
		}, nil},
		{"slice with nil items", []string{"./heapin.Twice", "&Reg{Items: []*Node{nil, nil}}"}, 0, []string{
			"Lean proved Twice.refuted : ¬ Twice.spec",
		}, nil},
	} {
		out, code := go2lean(append([]string{"refute"}, tc.args...)...)
		if code != tc.code {
			t.Errorf("%s: refute %v = %d, want %d:\n%s", tc.name, tc.args, code, tc.code, out)
			continue
		}
		for _, w := range tc.want {
			if !strings.Contains(out, w) {
				t.Errorf("%s: refute %v: no %q in:\n%s", tc.name, tc.args, w, out)
			}
		}
		for _, d := range tc.deny {
			if strings.Contains(out, d) {
				t.Errorf("%s: refute %v: %q in:\n%s", tc.name, tc.args, d, out)
			}
		}
	}

	// -keep writes the theorem, with the heap that it starts from; Lean
	// checks it.
	out, code := go2lean("refute", "-keep", "-cell", "c=&Counter{N: 5}", "./heapin.Add2", "c", "c")
	if code != 0 || !strings.Contains(out, "Wrote heapin/heapin_refute.lean") {
		t.Fatalf("refute -keep = %d:\n%s", code, out)
	}
	thm := readFile(t, "heapin/heapin_refute.lean")
	for _, w := range []string{
		"def go2leanRefuteMem : Mem :=\n  let s_Counter : Store Counter := default\n  let s_Counter := (s_Counter.alloc ({ N := (5 : Int64), Name := (GoString.ofList []), Hist := (Slice.ofList [] : (Slice Int64)) } : Counter)).2\n  { heapCounter := s_Counter }\n",
		"theorem Add2.refuted : ¬ Add2.spec := fun h =>\n  HeapM.not_triple_state (h (some (⟨0⟩ : Ref Counter)) (some (⟨0⟩ : Ref Counter))) go2leanRefuteMem (by decide) (by decide)\n",
		"#print axioms Add2.refuted\n",
	} {
		if !strings.Contains(thm, w) {
			t.Errorf("heapin_refute.lean has no %q:\n%s", w, thm)
		}
	}
	cmd := exec.Command("lake", "env", "lean", "heapin/heapin_refute.lean")
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Errorf("lake env lean heapin/heapin_refute.lean: %v\n%s", err, b)
	}
}
