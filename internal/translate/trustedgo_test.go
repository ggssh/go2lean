package translate

import (
	"go/version"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestTargetWaitGroupGo checks which goroutines of w.Go (Go 1.25) of a
// //lean:trusted function go2lean sees the wait of (issue #906). It needs
// go/types of Go 1.25: the unicode-target job of CI, which runs TestTarget with
// the target Go, does not skip it.
func TestTargetWaitGroupGo(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.25") < 0 {
		t.Skipf("sync.WaitGroup.Go needs Go 1.25, and this is %s", runtime.Version())
	}
	const start = "var w sync.WaitGroup; w.Go(func() { s[0] = 7 }); "
	const late = "can write the memory of its parameter s after it returns"
	for _, tc := range []struct {
		body, wantErr string
	}{
		{start + "w.Wait()", ""},
		{"w := &sync.WaitGroup{}; w.Go(func() { s[0] = 7 }); w.Wait()", ""},
		{"var w sync.WaitGroup; for i := range s { w.Go(func() { s[i] = 7 }) }; w.Wait()", ""},
		// Another use of the group can let Wait return too early.
		{start + "w.Done(); w.Wait()", late},
		{start + "w.Add(-1); w.Wait()", late},
		{start + "f := w.Done; f(); w.Wait()", late},
		{start + "p := &w; p.Done(); w.Wait()", late},
		{"w := p; w.Go(func() { s[0] = 7 }); p.Done(); w.Wait()", late},
		// The body does not wait, or not on each path.
		{start, late},
		{"var w sync.WaitGroup; w.Wait(); w.Go(func() { s[0] = 7 })", late},
		{start + "if len(s) > 1 { return }; w.Wait()", late},
		{start + "if len(s) > 1 { w.Wait() }", late},
		{start + "go func() { w.Wait() }()", late},
	} {
		dir := t.TempDir()
		src := "package p\n\nimport \"sync\"\n\nvar p *sync.WaitGroup\n\n//lean:trusted\nfunc F(s []int) { " + tc.body + " }\n"
		for name, text := range map[string]string{"go.mod": "module p\n\ngo 1.25\n", "p.go": src} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		_, err := Dir(dir, Options{})
		if tc.wantErr == "" && err != nil || tc.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tc.wantErr)) {
			t.Errorf("%s: error = %v, want %q", tc.body, err, tc.wantErr)
		}
	}
}

// TestTargetErrorsV2 checks two programs where encoding/json/v2 (Go 1.27) makes
// an error with the memory of a parameter from a nil pointer (issue #912).
func TestTargetErrorsV2(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.27") < 0 {
		t.Skipf("encoding/json/v2 needs Go 1.27, and this is %s", runtime.Version())
	}
	const decls = `
type B struct{ p []byte }

func (b *B) UnmarshalJSON(p []byte) error { b.p = p; return nil }

type E struct{ F B }

func (*E) Error() string { return "" }

//lean:trusted
func Mk(s []byte) (e error) {
	copy(s, "{\"F\":1}")
	f := func(m any) (string, error) { var x any = (*E)(nil); CALL }
	return template.Must(template.New("").Funcs(template.FuncMap{"f": f}).Parse("{{f .}}")).Execute(io.Discard, s)
}
`
	for name, files := range map[string]map[string]string{
		"any": {
			"p.go": "package p\n\nimport (\n\"encoding/json/v2\"\n\"io\"\n\"text/template\"\n)\n" + strings.Replace(decls, "CALL", `json.Unmarshal(m.([]byte), &x); return "", x.(error)`, 1),
		},
		"dep": {
			"p.go":       "package p\n\nimport (\n\"io\"\n\"p/dep\"\n\"text/template\"\n)\n" + strings.Replace(decls, "CALL", `return "", dep.U(m.([]byte), x).(error)`, 1),
			"dep/dep.go": "package dep\n\nimport \"encoding/json/v2\"\n\nfunc U(s []byte, x any) any { json.Unmarshal(s, &x); return x }\n",
		},
	} {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			files["go.mod"] = "module p\n\ngo 1.27\n"
			for name, text := range files {
				path := filepath.Join(dir, name)
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			const want = "Mk can put the memory of its parameter s in its result"
			if _, err := Dir(dir, Options{}); err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("error = %v, want %q", err, want)
			}
		})
	}
}
