package translate

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// TestBuildContext checks that the model is the one of the files and the
// settings of the go command, or that there is an error (issue #858). In each
// program Run gives 2 in Go, which `go run ./cmd` in the directory shows.
func TestBuildContext(t *testing.T) {
	const (
		get   = "package dep\n\n//lean:ensures true\nfunc Get() int { return %d }\n"
		app   = "package app\n\nimport \"example.com/m/dep\"\n\n//lean:ensures true\nfunc Run() int { return dep.Get() }\n"
		str   = "package app\n\nvar s = \"a\"\n\n//lean:ensures true\nfunc Run() int { return len(s) }\n"
		loops = "package app\n\n//lean:ensures true\nfunc Run() int {\n\ta := []int{0, 0}\n\tf := func() int { return 0 }\n\t//lean:decreases len(a) - i\n\tfor i := 0; i < len(a); i++ {\n\t\tif i == 0 {\n\t\t\tf = func() int { return i }\n\t\t}\n\t}\n\treturn f()\n}\n"
	)
	const slash = "package app\n\nimport \"path/filepath\"\n\n//lean:ensures true\nfunc Run() string { return filepath.Base(\"a/b\") }\n"
	const slashContract = "package app\n\nimport \"path/filepath\"\n\n//lean:ensures result == filepath.Base(\"a\\\\b\")\nfunc Run() string { return \"a\\\\b\" }\n\n//lean:trusted\nfunc sep() string { return filepath.Base(\"a\") }\n"
	const queryDep = "package app\n\nimport \"example.com/m/q\"\n\n//lean:ensures true\nfunc Run() int { return q.Run() }\n"
	const query = "package app\n\nimport \"net/url\"\n\n//lean:ensures true\nfunc Run() int {\n\t_, err := url.ParseQuery(\"a=b\")\n\tif err != nil {\n\t\treturn 2\n\t}\n\treturn 1\n}\n"
	const slashLoop = "package app\n\nimport \"path/filepath\"\n\n//lean:ensures true\nfunc Run(s string) int {\n\t//lean:invariant INV\n\t//lean:decreases 2 - i\n\tfor i := 0; i < 2; i++ {\n\t}\n\treturn 2\n}\n\n//lean:trusted\nfunc sep() string { return filepath.Base(\"a\") }\n"
	const changed = "app.go:7:16: unsupported: url.Parse in a program that can change GODEBUG while it runs ("
	one, two := strings.Replace(get, "%d", "1", 1), strings.Replace(get, "%d", "2", 1)
	// tagged is a program with a file of dep for the constraint tag, and
	// another one with no tag.
	tagged := func(tag string) map[string]string {
		return map[string]string{"app/app.go": app, "dep/a.go": "//go:build !(" + tag + ")\n\n" + one, "dep/b.go": "//go:build " + tag + "\n\n" + two}
	}
	oldLoops := `uses the loop variable i with Go before 1.22`
	for _, tc := range []struct {
		name  string
		files map[string]string
		env   map[string]string // DIR is the directory of the module
		err   string            // else the model of dep.Get gives 2
	}{
		{name: "tags", files: tagged("foo"), env: map[string]string{"GOFLAGS": "-tags=foo"}},
		{name: "two tags", files: tagged("foo && bar"), env: map[string]string{"GOFLAGS": "'-tags=foo bar'"}},
		{name: "plus build", env: map[string]string{"GOFLAGS": "-tags=foo"}, files: map[string]string{
			"app/app.go": app, "dep/a.go": "// +build !foo\n\n" + one, "dep/b.go": "// +build foo\n\n" + two}},
		{name: "go env -w", files: tagged("foo"), env: map[string]string{"GOENV": "DIR/goenv", "goenv": "GOFLAGS=-tags=foo\n"}},
		{name: "GOAMD64", files: tagged("amd64.v2"), env: map[string]string{"GOARCH": "amd64", "GOAMD64": "v2"}},
		{name: "GOEXPERIMENT", files: tagged("goexperiment.arenas"), env: map[string]string{"GOEXPERIMENT": "arenas"}},
		{name: "GOOS", files: map[string]string{"app/app.go": app, "dep/a_linux.go": one, "dep/a_darwin.go": two}, env: map[string]string{"GOOS": "darwin"}},
		{name: "GOARCH", files: map[string]string{"app/app.go": app, "dep/a_amd64.go": one, "dep/a_arm64.go": two}, env: map[string]string{"GOARCH": "arm64"}},
		{name: "cgo off", files: tagged("!cgo"), env: map[string]string{"CGO_ENABLED": "0"}},
		{name: "cgo same files", files: map[string]string{"app/app.go": app, "dep/a.go": two}},

		{name: "cgo tag", files: tagged("cgo"), err: "package example.com/m/dep has the file b.go only with cgo on"},
		{name: "cgo file", files: map[string]string{"app/app.go": app, "dep/a.go": one, "dep/b.go": "package dep\n\nimport \"C\"\n"},
			err: "package example.com/m/dep has the file b.go only with cgo on"},
		{name: "not cgo", files: map[string]string{"app/app.go": app, "dep/a.go": two, "dep/b.go": "//go:build !cgo\n\npackage dep\n"},
			err: "package example.com/m/dep has the file b.go not with cgo on"},
		{name: "32 bits", files: map[string]string{"app/app.go": app, "dep/a.go": two}, env: map[string]string{"GOARCH": "386"}, err: "GOARCH=386: the model is for an int of 64 bits"},
		{name: "filepath on Windows", files: map[string]string{"app/app.go": slash}, env: map[string]string{"GOOS": "windows"}, err: "app.go:6:37: unsupported: path/filepath for Windows"},
		{name: "filepath", files: map[string]string{"app/app.go": slash}},
		{name: "trusted filepath on Windows", files: map[string]string{"app/app.go": strings.Replace(slash, "//lean:ensures true", "//lean:trusted", 1)}, env: map[string]string{"GOOS": "windows"}},
		{name: "race", files: map[string]string{"app/app.go": app, "dep/a.go": two}, env: map[string]string{"GOFLAGS": "-race"}, err: "GOFLAGS has -race: go2lean reads the files that Go builds with cgo off"},
		{name: "go test flags", files: tagged("foo"), env: map[string]string{"GOFLAGS": "-tags=foo -e -json -shuffle=on -run=X"}},
		{name: "overlay", files: map[string]string{"app/app.go": app, "dep/a.go": one, "b": two}, env: map[string]string{"GOFLAGS": "-overlay=DIR/ov.json", "ov.json": `{"Replace": {"DIR/dep/a.go": "DIR/b"}}`},
			err: "GOFLAGS has -overlay="},
		{name: "ldflags", files: map[string]string{"app/app.go": str}, env: map[string]string{"GOFLAGS": "-ldflags=-X=example.com/m/app.s=ab"}, err: "GOFLAGS has -ldflags=-X"},

		{name: "filepath in a contract on windows", files: map[string]string{"app/app.go": slashContract}, env: map[string]string{"GOOS": "windows"},
			err: "app.go:5:16: unsupported: path/filepath for Windows or Plan 9:"},
		{name: "filepath in a contract on linux", files: map[string]string{"app/app.go": slashContract}, env: map[string]string{"GOOS": "linux"}},
		{name: "filepath in the contract of a trusted function on windows", files: map[string]string{"app/app.go": strings.Replace(slashContract, "//lean:ensures", "//lean:trusted\n//lean:ensures", 1)}, env: map[string]string{"GOOS": "windows"},
			err: "app.go:6:16: unsupported: path/filepath for Windows or Plan 9:"},
		{name: "filepath on plan9", files: map[string]string{"app/app.go": slash}, env: map[string]string{"GOOS": "plan9"}, err: "path/filepath for Windows or Plan 9"},
		{name: "query", files: map[string]string{"app/app.go": query}},
		{name: "query limit in GODEBUG", files: map[string]string{"app/app.go": query}, env: map[string]string{"GODEBUG": "urlmaxqueryparams=1"},
			err: "app.go:7:16: unsupported: a query of net/url with urlmaxqueryparams, which GODEBUG names"},
		{name: "query limit in GODEBUG for a method", files: map[string]string{"app/app.go": strings.Replace(query, "_, err := url.ParseQuery(\"a=b\")", "u, err := url.Parse(\"a\")\n\t_ = u.Query()", 1)}, env: map[string]string{"GODEBUG": "urlmaxqueryparams=1"},
			err: "app.go:8:8: unsupported: a query of net/url"},
		{name: "query limit in GODEBUG with no query", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1)}, env: map[string]string{"GODEBUG": "urlmaxqueryparams=1"}},
		{name: "query limit in the main package", files: map[string]string{"app/app.go": query, "tool/main.go": "//go:debug urlmaxqueryparams=1\npackage main\n\nfunc main() {}\n"}, err: "main.go names"},
		{name: "query in a dependency", files: map[string]string{"app/app.go": queryDep, "q/q.go": strings.Replace(query, "package app", "package q", 1)}},
		{name: "query limit in GODEBUG for a dependency", files: map[string]string{"app/app.go": queryDep, "q/q.go": strings.Replace(query, "package app", "package q", 1)}, env: map[string]string{"GODEBUG": "urlmaxqueryparams=1"},
			err: "q.go:7:16: unsupported: a query of net/url with urlmaxqueryparams, which GODEBUG names"},
		{name: "url.Parse and Setenv of GODEBUG", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/main.go": "package main\n\nimport \"os\"\n\nfunc main() { os.Setenv(\"GODEBUG\", \"urlstrictcolons=1\") }\n"}, err: changed},
		{name: "url.Parse and Setenv of GODEBUG, raw", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/main.go": "package main\n\nimport \"os\"\n\nfunc main() { os.Setenv(`GODEBUG`, ``) }\n"}, err: changed},
		{name: "url.Parse and Clearenv", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/main.go": "package main\n\nimport \"os\"\n\nfunc main() { os.Clearenv() }\n"}, err: changed},
		{name: "url.Parse and Unsetenv of a constant GODEBUG", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/a.go": "package main\n\nimport \"syscall\"\n\nfunc main() { syscall.Unsetenv(key) }\n", "tool/b.go": "package main\n\nconst key = \"GODEBUG\"\n"}, err: changed},
		{name: "url.Parse and Getenv of GODEBUG", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/a.go": "package main\n\nimport \"os\"\n\nfunc main() { os.Getenv(\"GODEBUG\") }\n", "tool/x/b.go": "package x\n\nimport \"os\"\n\nfunc F() { os.Setenv(\"A\", \"Clearenv\") }\n"}},
		{name: "url.Parse and Setenv of GODEBUG in a test", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/a_test.go": "package main\n\nimport \"os\"\n\nfunc init() { os.Setenv(\"GODEBUG\", \"\") }\n"}},
		{name: "url.Parse and a comment on GODEBUG", files: map[string]string{"app/app.go": strings.Replace(query, "url.ParseQuery(", "url.Parse(", 1), "tool/main.go": "package main\n\nimport \"os\"\n\nfunc main() { os.Exit(0) /* GODEBUG */ }\n"}},
		{name: "url.ParseQuery and Setenv of GODEBUG", files: map[string]string{"app/app.go": query, "tool/main.go": "package main\n\nimport \"os\"\n\nfunc main() { os.Setenv(\"GODEBUG\", \"\") }\n"}, err: "app.go:7:16: unsupported: url.ParseQuery in a program that can change GODEBUG while it runs (tool/main.go:5: "},
		{name: "invariant with filepath on windows", files: map[string]string{"app/app.go": strings.Replace(slashLoop, "INV", "0 <= i && len(filepath.Base(s)) >= 0", 1)}, env: map[string]string{"GOOS": "windows"},
			err: "app.go:7:19: unsupported: path/filepath for Windows or Plan 9"},
		{name: "invariant with filepath", files: map[string]string{"app/app.go": strings.Replace(slashLoop, "INV", "0 <= i && len(filepath.Base(s)) >= 0", 1)}},
		{name: "decreases with filepath on windows", files: map[string]string{"app/app.go": strings.NewReplacer("INV", "0 <= i", "2 - i", "2 - i + len(filepath.Base(s))").Replace(slashLoop)}, env: map[string]string{"GOOS": "windows"},
			err: "app.go:8:19: unsupported: path/filepath for Windows or Plan 9"},
		{name: "query limit in a test", files: map[string]string{"app/app.go": query, "tool/main_test.go": "//go:debug urlmaxqueryparams=1\npackage main\n"}},

		{name: "file version", files: map[string]string{"app/app.go": "//go:build go1.21\n\n" + loops}, err: oldLoops},
		{name: "file version 1.22", files: map[string]string{"app/app.go": "//go:build go1.22\n\n" + strings.Replace(loops, "return i }", "return 2 }", 1), "go.mod": "module example.com/m\n\ngo 1.24\n"}},
		{name: "file version 1.22 in an older module", files: map[string]string{"app/app.go": "//go:build go1.22\n\n" + loops, "go.mod": "module example.com/m\n\ngo 1.21\n"}},
		{name: "error of a dependency with -e", files: map[string]string{"app/app.go": app, "dep/a.go": "package dep\n\nfunc Get() int { return x }\n"}, env: map[string]string{"GOFLAGS": "-e"}, err: "undefined: x"},
		{name: "modfile", files: map[string]string{"app/app.go": loops, "alt.mod": "module example.com/m\n\ngo 1.21\n"}, env: map[string]string{"GOFLAGS": "-modfile=DIR/alt.mod"}, err: oldLoops},
		{name: "comment in go.mod", files: map[string]string{"app/app.go": loops, "go.mod": "module example.com/m\n\ngo 1.21 // old\n"}, err: oldLoops},
		{name: "no go line", files: map[string]string{"app/app.go": loops, "go.mod": "module example.com/m\n"}, err: oldLoops},

		{name: "embed", files: map[string]string{"app/a.txt": "ab", "app/app.go": "package app\n\nimport _ \"embed\"\n\n//go:embed a.txt\n\n// s is a file.\nvar s string\n\n//lean:ensures true\nfunc Run() int { return len(s) }\n"},
			err: "a package-level variable with a //go:embed line"},
		{name: "embed of a variable that a function writes", files: map[string]string{"app/a.txt": "ab", "app/app.go": "package app\n\nimport _ \"embed\"\n\n//go:embed a.txt\nvar s string\n\n//lean:ensures true\nfunc Run() int { return len(s) }\n\n//lean:ensures true\nfunc Set() { s = \"\" }\n"},
			err: "app.go:6:5: unsupported: a package-level variable with a //go:embed line"},
		{name: "embed after another comment", files: map[string]string{"app/a.txt": "ab", "app/app.go": "// Package app has a file.\npackage app\n\nimport _ \"embed\"\n\n// A comment.\n\n//go:embed a.txt\nvar s string\n\n//lean:ensures true\nfunc Run() int { return len(s) }\n"},
			err: "app.go:9:5: unsupported: a package-level variable with a //go:embed line"},
		{name: "embed in a group", files: map[string]string{"app/a.txt": "ab", "app/app.go": "package app\n\nimport _ \"embed\"\n\nvar (\n\tn = 0\n\t//go:embed a.txt\n\ts string\n)\n\n//lean:ensures true\nfunc Run() int { return len(s) + n }\n"},
			err: "app.go:8:2: unsupported: a package-level variable with a //go:embed line"},
		{name: "embed of another variable", files: map[string]string{"app/a.txt": "ab", "app/app.go": "package app\n\nimport _ \"embed\"\n\nvar (\n\tn = 2\n\t//go:embed a.txt\n\ts string\n\tm = 0\n)\n\n//lean:ensures true\nfunc Run() int { return n + m }\n\nfunc S() string { return s }\n"}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for _, k := range []string{"GOFLAGS", "GOARCH", "GOOS", "GOAMD64", "GOEXPERIMENT", "GODEBUG", "GOWORK"} {
				t.Setenv(k, "")
			}
			t.Setenv("CGO_ENABLED", "1")
			files := map[string]string{"go.mod": "module example.com/m\n\ngo 1.24\n",
				"cmd/main.go": "package main\n\nimport \"example.com/m/app\"\n\nfunc main() { println(app.Run()) }\n"}
			for f, s := range tc.files {
				files[f] = s
			}
			for k, v := range tc.env {
				v = strings.ReplaceAll(v, "DIR", dir)
				if strings.ToUpper(k) == k {
					t.Setenv(k, v)
				} else {
					files[k] = v
				}
			}
			for f, s := range files {
				f = filepath.Join(dir, f)
				if err := os.MkdirAll(filepath.Dir(f), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(f, []byte(s), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			_, err := Dir(filepath.Join(dir, "app"), Options{})
			if tc.err != "" {
				if err == nil || !strings.Contains(err.Error(), tc.err) {
					t.Fatalf("error = %v, want %q", err, tc.err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if _, ok := files["dep/b.go"]; !ok && files["dep/a_linux.go"]+files["dep/a_amd64.go"] == "" {
				return
			}
			res, err := Dir(filepath.Join(dir, "dep"), Options{})
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(res.Gen, "return 2") {
				t.Errorf("the model is not the one of the file that Go builds:\n%s", res.Gen)
			}
		})
	}
}

// writeFiles writes files in a new directory, and gives the directory.
func writeFiles(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for f, s := range files {
		f = filepath.Join(dir, f)
		if err := os.MkdirAll(filepath.Dir(f), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(f, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// TestGoFilesCgo checks that the files are those for cgo off, also with cgo on.
func TestGoFilesCgo(t *testing.T) {
	t.Setenv("CGO_ENABLED", "1")
	dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "a.go": "//go:build cgo\n\npackage p\n", "b.go": "//go:build !cgo\n\npackage p\n"})
	files, err := GoFiles(dir)
	if err != nil {
		t.Fatal(err)
	}
	if want := []string{filepath.Join(dir, "b.go")}; !slices.Equal(files, want) {
		t.Errorf("GoFiles = %q, want %q", files, want)
	}
}

// TestSystemFileVersion checks that a concurrent program with an old Go
// version in a //go:build line has the model of a module with that version: the
// goroutines share the variable of the loop (issue #858).
func TestSystemFileVersion(t *testing.T) {
	const line = "//go:build go1.21\n\n"
	for name, loop := range map[string]string{"for": "for i := 0; i < 2; i++ {", "range": "for i := range [2]int{} {"} {
		src := "package p\n\nimport \"sync\"\n\n//lean:system\nfunc S() {\n\tvar wg sync.WaitGroup\n\t" + loop + "\n\t\twg.Add(1)\n\t\tgo func() {\n\t\t\tdefer wg.Done()\n\t\t\tif i > 5 {\n\t\t\t\tpanic(\"i\")\n\t\t\t}\n\t\t}()\n\t}\n\twg.Wait()\n}\n"
		gen := func(version, src string) string {
			res, err := Dir(writeFiles(t, map[string]string{"go.mod": "module p\n\ngo " + version + "\n", "p.go": src}), Options{})
			if err != nil {
				return err.Error()
			}
			return res.Gen
		}
		old, file, now := gen("1.21", "// a\n\n"+src), gen("1.24", line+src), gen("1.24", "// a\n\n"+src)
		if file != old {
			t.Errorf("%s: the model for the line in the file is not the one for go 1.21 in go.mod:\n%s\n%s", name, file, old)
		}
		if file == now {
			t.Errorf("%s: the model for go 1.21 is the one for go 1.24:\n%s", name, file)
		}
	}
}

// TestTrimpath checks that go2lean finds the files of a dependency also if the
// positions of its export data have no directory: dep.Set writes the slice of
// its caller (issue #858).
func TestTrimpath(t *testing.T) {
	t.Setenv("GOFLAGS", "-trimpath")
	dir := writeFiles(t, map[string]string{
		"go.mod":     "module example.com/m\n\ngo 1.24\n",
		"dep/dep.go": "package dep\n\n//lean:ensures true\nfunc Set(s []int) {\n\tif len(s) > 0 {\n\t\ts[0] = 2\n\t}\n}\n",
		"app/app.go": "package app\n\nimport \"example.com/m/dep\"\n\n//lean:ensures true\nfunc Run() int {\n\ts := []int{1}\n\tdep.Set(s)\n\treturn s[0]\n}\n",
	})
	res, err := Dir(filepath.Join(dir, "app"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(res.Gen, "s := r") {
		t.Errorf("the write of dep.Set is lost:\n%s", res.Gen)
	}
}

func TestCheckGoFlags(t *testing.T) {
	for flags, want := range map[string]string{
		"":                              "",
		"-mod=mod -trimpath --tags=a,b": "",
		"'-gcflags=all=-N -l' -v":       "",
		"-gcflags=-m=2":                 "",
		"-ldflags=-s":                   "",
		"\"-ldflags=-s -w\" -v":         "",
		"'-gcflags=-S -m=3 -m'":         "",
		"-asmflags=-trimpath":           "",
		"-asmflags=all=-trimpath=/a":    "",
		"-shuffle=on -fullpath -json -run=X -skip=Y -bench=. -benchmem -cpu=1,2 -e": "",
		"-gcflags=-B":                    "-gcflags=-B",
		"'-gcflags=all=-N -B'":           "-gcflags=all=-N -B",
		"-gcflags=example.com/a=-lang=x": "-gcflags=example.com/a=-lang=x",
		"-v '-ldflags=-s -X a.b=c'":      "-ldflags=-s -X a.b=c",
		"-ldflags=all=@args":             "-ldflags=all=@args",
		"-v -overlay=o.json":             "-overlay=o.json",
		"--overlay=o.json":               "--overlay=o.json",
		"-toolexec=x":                    "-toolexec=x",
		"-asmflags=-D=x":                 "-asmflags=-D=x",
		"-compiler=gccgo":                "-compiler=gccgo",
		"-race":                          "-race",
		"-msan":                          "-msan",
		"-asan":                          "-asan",
		"-newflag=x":                     "-newflag=x",
	} {
		err := checkGoFlags(flags)
		if want == "" && err != nil || want != "" && (err == nil || !strings.Contains(err.Error(), "GOFLAGS has "+want+":")) {
			t.Errorf("checkGoFlags(%q) = %v, want %q", flags, err, want)
		}
	}
	if got, want := splitFlags(" a  'b c'\t\"d'e\" f"), []string{"a", "b c", "d'e", "f"}; !slices.Equal(got, want) {
		t.Errorf("splitFlags = %q, want %q", got, want)
	}
}

// TestCheckPlatform checks the settings for which the model is not (issues
// #858, #898).
func TestCheckPlatform(t *testing.T) {
	for _, c := range []struct {
		s  goSettings
		ok bool
	}{
		{goSettings{GOARCH: "amd64", GOAMD64: "v1", GOVERSION: "go1.27.4"}, true},
		{goSettings{GOARCH: "amd64", GOAMD64: "v2", GOVERSION: "go1.27.4"}, true},
		{goSettings{GOARCH: "amd64", GOAMD64: "v3", GOVERSION: "go1.24.11"}, true},
		{goSettings{GOARCH: "arm64", GOAMD64: "v3", GOVERSION: "go1.27.4"}, true},
		{goSettings{GOARCH: "amd64", GOAMD64: "v3", GOVERSION: "go1.24.11 X:arenas"}, true},
		{goSettings{GOARCH: "amd64", GOAMD64: "v3", GOVERSION: "go1.25.0"}, false},
		{goSettings{GOARCH: "amd64", GOAMD64: "v3", GOVERSION: "go1.26.0"}, false},
		{goSettings{GOARCH: "amd64", GOAMD64: "v4", GOVERSION: "go1.27.4"}, false},
		{goSettings{GOARCH: "amd64", GOAMD64: "v3", GOVERSION: "go1.26.0 X:jsonv2"}, false},
		{goSettings{GOARCH: "amd64", GOAMD64: "v3", GOVERSION: "devel go1.28-1234"}, false},
		{goSettings{GOARCH: "arm", GOVERSION: "go1.24.11"}, false},
	} {
		if err := checkPlatform(c.s); (err == nil) != c.ok {
			t.Errorf("checkPlatform(%v) = %v", c.s, err)
		}
	}
}

// TestCheckBuildSettings checks that checkBuild gets each setting from the go
// command: checkPlatform accepts a setting that is missing.
func TestCheckBuildSettings(t *testing.T) {
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOAMD64", "v2")
	t.Setenv("GOFLAGS", "-tags=foo")
	t.Setenv("CGO_ENABLED", "0")
	t.Setenv("GOWORK", "off")
	out, err := exec.Command("go", "env", "GOVERSION").Output()
	if err != nil {
		t.Fatal(err)
	}
	got, err := checkBuild(".")
	want := goSettings{GOARCH: "amd64", GOAMD64: "v2", GOFLAGS: "-tags=foo", GOVERSION: strings.TrimSpace(string(out)), GOWORK: "off", CGO_ENABLED: "0"}
	if err != nil || got != want {
		t.Errorf("checkBuild = %+v, %v, want %+v", got, err, want)
	}
}

// TestJSONV2 checks that a call of encoding/json is an error if Go makes the
// package with version 2 (issue #899), and only then. go list gives the
// imports, so the test does not need Go 1.26.
func TestJSONV2(t *testing.T) {
	for _, c := range []struct {
		doc     string
		imports []string
		err     string
	}{
		{"//lean:ensures true", []string{"bytes"}, ""},
		{"//lean:ensures true", []string{"bytes", "encoding/json/v2"}, "p.go:7:17: unsupported: encoding/json made with encoding/json/v2"},
		{"//lean:trusted", []string{"encoding/json/v2"}, ""},
	} {
		src := "package p\n\nimport \"encoding/json\"\n\n" + c.doc + "\nfunc F(s string) int {\n\tb, err := json.Marshal(s)\n\tif err != nil {\n\t\treturn 0\n\t}\n\treturn len(b)\n}\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{goPackages: map[string]listedPackage{"encoding/json": {Imports: c.imports}}})
		if c.err == "" && err != nil || c.err != "" && (err == nil || !strings.Contains(err.Error(), c.err)) {
			t.Errorf("%s %v: error = %v, want %q", c.doc, c.imports, err, c.err)
		}
	}
}

// TestURLVersion checks that a call of net/url is an error for a Go that the
// model was not compared with (issue #903).
func TestURLVersion(t *testing.T) {
	for v, ok := range map[string]bool{"go1.24": true, "go1.24.13": true, "go1.26.0 X:jsonv2": true, "go1.28rc1": true, "go1.28.3": true,
		"go1.23.12": false, "go1.29rc1": false, "go2.0": false, "devel go1.28-1234": false, "": false} {
		src := "package p\n\nimport \"net/url\"\n\n//lean:ensures true\nfunc F(s string) string { return url.QueryEscape(s) }\n"
		_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{goPackages: map[string]listedPackage{"net/url": {}}, settings: goSettings{GOVERSION: v}})
		if ok && err != nil || !ok && (err == nil || !strings.Contains(err.Error(), "p.go:6:38: unsupported: net/url of "+v+": the model is for Go 1.24 to 1.28")) {
			t.Errorf("%q: error = %v, want an error: %t", v, err, !ok)
		}
	}
}

// TestSetGODEBUG checks which modules can change GODEBUG while the program runs
// (issue #903): app.Run calls url.Parse twice, and the setting urlstrictcolons
// can change between the calls.
func TestSetGODEBUG(t *testing.T) {
	const app = "package app\n\nimport (\n\t\"net/url\"\n\n\t\"example.com/m/q\"\n)\n\n//lean:ensures true\nfunc Run() int {\n\t_, e1 := url.Parse(\"http://::1/\")\n\tq.Set()\n\t_, e2 := url.Parse(\"http://::1/\")\n\tif (e1 == nil) == (e2 == nil) {\n\t\treturn 1\n\t}\n\treturn 2\n}\n"
	const names = "package names\n\nimport \"os\"\n\n//lean:ensures true\nfunc Set(k, v string) { os.Setenv(k, v) }\n"
	// set is package q, with a function Set that calls or does s.
	set := func(imp, s string) string {
		return "package q\n\nimport \"" + imp + "\"\n\n//lean:ensures true\nfunc Set() {\n\t" + s + "\n}\n"
	}
	for _, c := range []struct {
		name  string
		files map[string]string
		where string // the place in the error, or "" for no error
	}{
		{"a wrapper in another package", map[string]string{"names/n.go": names, "q/q.go": set("example.com/m/names", `names.Set("GODEBUG", "urlstrictcolons=1")`)}, "names/n.go:6"},
		{"a key from data", map[string]string{"names/n.go": names, "q/q.go": set("example.com/m/names", `names.Set("A", "b")`)}, "names/n.go:6"},
		{"a constant of another package", map[string]string{"names/n.go": "package names\n\nconst Key = \"GODEBUG\"\n", "q/q.go": "package q\n\nimport (\n\t\"os\"\n\n\t\"example.com/m/names\"\n)\n\n//lean:ensures true\nfunc Set() { os.Setenv(names.Key, \"\") }\n"}, "q/q.go:10"},
		{"a function variable of another package", map[string]string{"names/n.go": "package names\n\nimport \"os\"\n\nvar Set = os.Setenv\n", "q/q.go": "package q\n\nimport \"example.com/m/names\"\n\n//lean:trusted\nfunc Set() { names.Set(\"GODEBUG\", \"\") }\n"}, "names/n.go:5"},
		{"a literal", map[string]string{"q/q.go": set("os", `os.Setenv("GODEBUG", "")`)}, "q/q.go:7"},
		{"a literal with an escape", map[string]string{"q/q.go": set("os", `os.Setenv("\x47ODEBUG", "")`)}, "q/q.go:7"},
		{"a sum of literals", map[string]string{"q/q.go": set("os", `os.Setenv("GO"+"DEBUG", "")`)}, "q/q.go:7"},
		{"a constant", map[string]string{"q/q.go": set("os", `os.Setenv(key, "")`), "q/key.go": "package q\n\nconst key = \"GODEBUG\"\n"}, "q/q.go:7"},
		{"Unsetenv", map[string]string{"q/q.go": set("os", `os.Unsetenv("GODEBUG")`)}, "q/q.go:7"},
		{"syscall", map[string]string{"q/q.go": "package q\n\nimport \"syscall\"\n\n//lean:trusted\nfunc Set() { syscall.Setenv(\"GODEBUG\", \"\") }\n"}, "q/q.go:6"},
		{"a function value", map[string]string{"q/q.go": "package q\n\nimport \"os\"\n\n//lean:trusted\nfunc Set() {\n\tf := os.Setenv\n\tf(\"GODEBUG\", \"\")\n}\n"}, "q/q.go:7"},
		{"a function value as an argument", map[string]string{"q/q.go": "package q\n\nimport \"os\"\n\n//lean:trusted\nfunc Set() { with(os.Setenv, \"A\", \"GODEBUG\") }\n\nfunc with(f func(k, v string) error, v, k string) { f(k, v) }\n"}, "q/q.go:6"},
		{"testing.T", map[string]string{"q/q.go": "package q\n\nimport \"testing\"\n\nvar t testing.T\n\n//lean:trusted\nfunc Set() { t.Setenv(\"GODEBUG\", \"\") }\n"}, "q/q.go:8"},
		{"Clearenv", map[string]string{"q/q.go": "package q\n\nimport \"os\"\n\n//lean:trusted\nfunc Set() { os.Clearenv() }\n"}, "q/q.go:6"},
		{"linkname", map[string]string{"q/q.s": "", "q/q.go": "package q\n\nimport _ \"unsafe\"\n\n//go:linkname set syscall.Setenv\nfunc set(k, v string) error\n\n//lean:trusted\nfunc Set() { set(\"GODEBUG\", \"\") }\n"}, "q/q.go:5"},

		{"another key", map[string]string{"q/q.go": set("os", `os.Setenv("A", "GODEBUG")`+"\n\tos.Unsetenv(`B`)")}, ""},
		{"Getenv", map[string]string{"q/q.go": set("os", `_ = os.Getenv("GODEBUG") // os.Setenv(k, v)`)}, ""},
		{"another module", map[string]string{"q/q.go": set("os", `_ = os.Getenv("A")`), "other/go.mod": "module other\n", "other/n.go": names}, ""},
		{"a test", map[string]string{"q/q.go": set("os", `_ = os.Getenv("A")`), "q/q_test.go": strings.Replace(names, "package names", "package q", 1)}, ""},
	} {
		t.Run(c.name, func(t *testing.T) {
			t.Setenv("GODEBUG", "")
			files := map[string]string{"go.mod": "module example.com/m\n\ngo 1.24\n", "app/app.go": app}
			for f, s := range c.files {
				files[f] = s
			}
			_, err := Dir(filepath.Join(writeFiles(t, files), "app"), Options{})
			if c.where == "" {
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			want := "app.go:11:15: unsupported: url.Parse in a program that can change GODEBUG while it runs (" + c.where + ": Clearenv"
			if err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("error = %v, want %q", err, want)
			}
		})
	}
}

// TestURLLimit checks the places that can set the limit of the parameters of a
// query (issue #903). The go command of Go 1.24.7 does not know the setting, and
// rejects it in go.mod, so TestBuildContext cannot have these.
func TestURLLimit(t *testing.T) {
	const mod, set = "module m\n\ngo 1.24\n", "\ngodebug (\n\turlmaxqueryparams=1\n)\n"
	for _, c := range []struct {
		files map[string]string
		s     goSettings
		want  string
	}{
		{nil, goSettings{}, ""},
		{map[string]string{"go.mod": mod + set}, goSettings{}, "go.mod"},
		{map[string]string{"alt.mod": mod + set}, goSettings{}, ""},
		{map[string]string{"alt.mod": mod + set}, goSettings{GOFLAGS: "-mod=mod -modfile=DIR/alt.mod"}, "alt.mod"},
		{map[string]string{"alt.mod": mod + set}, goSettings{GOFLAGS: "'--modfile=../alt.mod'"}, "alt.mod"},
		{map[string]string{"go.work": set}, goSettings{}, ""},
		{map[string]string{"go.work": set}, goSettings{GOWORK: "DIR/go.work"}, "go.work"},
		{map[string]string{"go.work": set}, goSettings{GOWORK: "off"}, ""},
		{map[string]string{"cmd/a/main.go": "//go:debug urlmaxqueryparams=1\npackage main\n"}, goSettings{}, "main.go"},
		{map[string]string{"testdata/x/main.go": "//go:debug urlmaxqueryparams=1\npackage main\n"}, goSettings{}, "main.go"},
		{map[string]string{"cmd/a/main_test.go": "//go:debug urlmaxqueryparams=1\npackage main\n"}, goSettings{}, ""},
		{map[string]string{"other/go.mod": mod + set, "other/a.go": "// urlmaxqueryparams\npackage a\n"}, goSettings{}, ""},
	} {
		files := map[string]string{"go.mod": mod, "app/a.go": "package app\n"}
		for f, s := range c.files {
			files[f] = s
		}
		dir := writeFiles(t, files)
		c.s.GOFLAGS, c.s.GOWORK = strings.ReplaceAll(c.s.GOFLAGS, "DIR", dir), strings.ReplaceAll(c.s.GOWORK, "DIR", dir)
		c.s.dir = filepath.Join(dir, "app")
		tr := &translator{opts: Options{settings: c.s}}
		if got := tr.urlLimitIn(); got == "" != (c.want == "") || got != "" && filepath.Base(got) != c.want {
			t.Errorf("%v %v: urlLimitIn = %q, want %q", c.files, c.s, got, c.want)
		}
	}
}

// TestGoFilesError checks that an error of go list is not lost.
func TestGoFilesError(t *testing.T) {
	dir := writeFiles(t, map[string]string{"go.mod": "module m\n\ngo 1.24\n", "a.go": "//go:build (\n\npackage p\n"})
	if files, err := GoFiles(dir); err == nil || errors.Is(err, ErrNoGoFiles) || !strings.Contains(err.Error(), "missing close paren") {
		t.Errorf("GoFiles = %q, %v, want the error of the constraint", files, err)
	}
}

// TestWriteThroughTwoPackages checks that go2lean finds the write of a
// function of a package that only a dependency imports: Run gives 2 in Go.
func TestWriteThroughTwoPackages(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":    "module example.com/m\n\ngo 1.24\n",
		"dep2/a.go": "package dep2\n\n//lean:ensures true\nfunc Set(s []int) {\n\tif len(s) > 0 {\n\t\ts[0] = 2\n\t}\n}\n",
		"dep/a.go":  "package dep\n\nimport \"example.com/m/dep2\"\n\n//lean:ensures true\nfunc Set(s []int) { dep2.Set(s) }\n",
		"app/a.go":  "package app\n\nimport \"example.com/m/dep\"\n\n//lean:ensures result == 1\nfunc Run() int {\n\ts := []int{1}\n\tdep.Set(s)\n\tif len(s) == 0 {\n\t\treturn 1\n\t}\n\treturn s[0]\n}\n",
	})
	res, err := Dir(filepath.Join(dir, "app"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(res.Gen, "s := r") {
		t.Errorf("the write of dep2.Set is lost:\n%s", res.Gen)
	}
}
