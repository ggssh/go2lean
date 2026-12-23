package translate

import (
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

func TestGolden(t *testing.T) {
	golden.Run(t, "testdata", func(src []byte) (string, error) {
		res, err := Sources(map[string][]byte{"input.go": src}, Options{})
		if err != nil {
			return "", err
		}
		return res.Gen, nil
	})
}

// TestExamplesUpToDate checks that the Lean model next to each Go example,
// examples/<dir>/<pkg>_gen.lean, is the output of the translator. Run
// `go run ./cmd/go2lean gen ./examples/<dir>` to update one.
func TestExamplesUpToDate(t *testing.T) {
	root := filepath.Join("..", "..")
	dirs, err := os.ReadDir(filepath.Join(root, "examples"))
	if err != nil {
		t.Fatal(err)
	}
	n := 0
	// pooldeadlock has a deadlock on purpose, so its safety proof is false:
	// it has no Lean files. internal/explore tests it.
	skip := map[string]bool{"pooldeadlock": true}
	for _, d := range dirs {
		if skip[d.Name()] {
			continue
		}
		dir := filepath.Join(root, "examples", d.Name())
		res, err := Dir(dir, Options{})
		if err != nil {
			// Each example has a generated model: an example that the
			// translator rejects is an error, not a skip (examples/list was
			// rejected from #105 to #87 and the test did not see it).
			t.Errorf("%s: not translated: %v", d.Name(), strings.Split(err.Error(), "\n")[0])
			continue
		}
		n++
		if want := "examples." + d.Name(); res.Namespace != want {
			t.Errorf("%s: namespace %s, want %s", d.Name(), res.Namespace, want)
		}
		file := filepath.Join(dir, GenFile(res.Package.Name()))
		want, err := os.ReadFile(file)
		if err != nil {
			t.Errorf("%s: %v", d.Name(), err)
			continue
		}
		if string(want) != res.Gen {
			t.Errorf("%s is not up to date; run go run ./cmd/go2lean gen ./examples/%s", file, d.Name())
		}
	}
	if n == 0 {
		t.Error("no example was translated")
	}
}

// TestStdUpToDate checks that the translations in lean/Go2Lean/Gen are the
// output of the translator for the copies of standard library packages in
// std/. Run `go run ./cmd/go2lean gen -lib std/<dir>` to update one.
func TestStdUpToDate(t *testing.T) {
	root := filepath.Join("..", "..")
	for _, p := range libPackages {
		dir := filepath.Join(root, "std", strings.ToLower(p.module))
		res, err := Dir(dir, Options{Lib: true})
		if err != nil {
			t.Errorf("%s: %v", dir, err)
			continue
		}
		want, err := os.ReadFile(filepath.Join(root, "lean", "Go2Lean", "Gen", pascal(res.Package.Name())+".lean"))
		if err != nil {
			t.Errorf("%s: %v", dir, err)
			continue
		}
		if string(want) != res.Gen {
			t.Errorf("lean/Go2Lean/Gen/%s.lean is not up to date; run go run ./cmd/go2lean gen -lib %s", pascal(res.Package.Name()), dir)
		}
	}
}

// TestLibFuncs checks that libPackages has the exported functions of each
// copy in std/.
func TestLibFuncs(t *testing.T) {
	for path, p := range libPackages {
		dir := filepath.Join("..", "..", "std", strings.ToLower(p.module))
		pkgs, err := parser.ParseDir(token.NewFileSet(), dir, func(fi os.FileInfo) bool {
			return !strings.HasSuffix(fi.Name(), "_test.go")
		}, 0)
		if err != nil {
			t.Fatal(err)
		}
		var got, want []string
		for _, pkg := range pkgs {
			for _, f := range pkg.Files {
				for _, d := range f.Decls {
					if fd, ok := d.(*ast.FuncDecl); ok && fd.Recv == nil && fd.Name.IsExported() {
						got = append(got, fd.Name.Name)
					}
				}
			}
		}
		for name := range p.funcs {
			want = append(want, name)
		}
		sort.Strings(got)
		sort.Strings(want)
		if strings.Join(got, " ") != strings.Join(want, " ") {
			t.Errorf("%s: the copy has %v, libPackages has %v", path, got, want)
		}
	}
}

func TestProofFile(t *testing.T) {
	res := &Result{
		Names:   Names{GenModule: "r.m.m_gen", ProofModule: "r.m.m_proofs", Namespace: "r.m"},
		Package: types.NewPackage("example.com/r/m", "m"),
		Funcs:   []Func{{Name: "F", Params: []string{"x"}}, {Name: "G"}},
	}
	first := ProofFile(res, "")
	for _, s := range []string{"import r.m.m_gen\n", "namespace r.m\n", "theorem F.correct : F.spec := by\n  intro x\n  go_verify [F]", "theorem G.correct", "go_spec G.correct", "end r.m"} {
		if !strings.Contains(first, s) {
			t.Errorf("new proof file has no %q:\n%s", s, first)
		}
	}
	// A proof that a person wrote stays, and a new function gets a stub.
	edited := strings.Replace(first, "  go_verify [F]", "  my_proof", 1)
	res.Funcs = append(res.Funcs, Func{Name: "H"})
	second := ProofFile(res, edited)
	if !strings.Contains(second, "  my_proof") || !strings.Contains(second, "theorem H.correct") {
		t.Errorf("proof file after a new function:\n%s", second)
	}
	if strings.Index(second, "theorem H.correct") > strings.LastIndex(second, "end r.m") {
		t.Errorf("the new stub is after the end of the namespace:\n%s", second)
	}
	if ProofFile(res, second) != second {
		t.Error("ProofFile changed a file that has all the proofs")
	}
	// A new //lean:always condition of a system gets a stub.
	res.Systems = []string{"Run"}
	res.Always = []Always{{System: "Run", N: 1, Text: "len(ch) <= 2"}}
	withAlways := ProofFile(res, second)
	for _, s := range []string{"theorem Run.safe ", "theorem Run.always_1 : Conc.Always Run.system (fun s => Conc.holds Run.invariant_1 s = true)", "`len(ch) <= 2`"} {
		if !strings.Contains(withAlways, s) {
			t.Errorf("proof file with a //lean:always has no %q:\n%s", s, withAlways)
		}
	}
	if ProofFile(res, withAlways) != withAlways {
		t.Error("ProofFile changed a file that has the proof of each condition")
	}
	res.Systems, res.Always = nil, nil
	// A call of a new package imports its proofs, after the model.
	res.Deps = []Dep{{Path: "example.com/r/n", Names: Names{GenModule: "r.n.n_gen", ProofModule: "r.n.n_proofs", Namespace: "r.n"}}}
	third := ProofFile(res, second)
	if !strings.Contains(third, "import r.m.m_gen\nimport r.n.n_proofs\n") {
		t.Errorf("no import of the proofs of a new dependency:\n%s", third)
	}
}

// TestLoopVarOldGo checks that a function literal cannot use a loop variable
// in a module with Go before 1.22, where all the iterations share the
// variable, and that it can in Go 1.22 and later.
func TestLoopVarOldGo(t *testing.T) {
	src := `package p

//lean:ensures result >= 0
func F(a []int) int {
	n := 0
	//lean:invariant 0 <= i && i <= len(a)
	//lean:decreases len(a) - i
	for i := 0; i < len(a); i++ {
		g := func() int { return i }
		n = g()
	}
	if n < 0 {
		return 0
	}
	return n
}
`
	for _, tc := range []struct {
		goVersion string
		wantErr   bool
	}{{"1.21", true}, {"1.22", false}} {
		dir := t.TempDir()
		if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module p\n\ngo "+tc.goVersion+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		_, err := Dir(dir, Options{})
		if (err != nil) != tc.wantErr || (err != nil && !strings.Contains(err.Error(), "loop variable i")) {
			t.Errorf("go %s: error = %v, want error %v", tc.goVersion, err, tc.wantErr)
		}
	}
}

// TestBuildConstraints checks that Dir and Needs read only the files that
// go build uses: not the test files, and not the files that a build
// constraint, a GOOS file name or import "C" excludes.
func TestBuildConstraints(t *testing.T) {
	dir := filepath.Join("testdata", "buildtags")
	files, err := GoFiles(dir)
	if err != nil {
		t.Fatal(err)
	}
	var got []string
	for _, f := range files {
		got = append(got, filepath.Base(f))
	}
	if want := []string{"a.go", "which_used.go"}; !slices.Equal(got, want) {
		t.Errorf("GoFiles = %q, want %q", got, want)
	}
	t.Setenv("CGO_ENABLED", "1")
	if _, err := Dir(dir, Options{}); err == nil || !strings.Contains(err.Error(), "cgo_only.go only with cgo on") {
		t.Errorf("Dir with cgo on: %v, want an error for cgo_only.go", err)
	}
	if _, err := Needs(dir, Options{}); err != nil {
		t.Errorf("Needs with cgo on: %v", err)
	}
	t.Setenv("CGO_ENABLED", "0")
	if _, err := Dir(dir, Options{}); err != nil {
		t.Errorf("Dir: %v", err)
	}
	if _, err := Needs(dir, Options{}); err != nil {
		t.Errorf("Needs: %v", err)
	}
	if _, err := GoFiles("testdata"); !errors.Is(err, ErrNoGoFiles) {
		t.Errorf("GoFiles(testdata) = %v, want ErrNoGoFiles", err)
	}
}

// TestInternalError checks that a panic in the translation of one declaration
// is an error with the position of the declaration, and that the translation
// goes on with the next one.
func TestInternalError(t *testing.T) {
	src := "package p\n\nfunc F() int { return 1 }\n"
	tr, err := check(map[string][]byte{"p.go": []byte(src)}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	tr.scope = tr.newScope()
	fd := tr.funcDecls()[0]
	tr.attempt(tr.info.Defs[fd.Name], fd, func() { panic("boom") })
	if len(tr.errs) != 1 || tr.errs[0].Kind != Internal || tr.errs[0].Pos.Line != 3 ||
		!strings.Contains(tr.errs[0].Msg, "internal error: boom") {
		t.Errorf("errors = %v", tr.errs)
	}
	err = tr.internalError("boom")
	if !strings.Contains(err.Error(), "p.go:3:1") {
		t.Errorf("internalError = %v", err)
	}
}
