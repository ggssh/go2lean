package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"github.com/kitproj/go2lean/internal/translate"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write the golden files of the go2lean needs tests")

// TestNeeds runs go2lean needs on the module in testdata/needs and compares
// the output with the golden files in testdata. Run
// `go test ./cmd/go2lean -run TestNeeds -update` to write them again.
func TestNeeds(t *testing.T) {
	golden, err := filepath.Abs("testdata")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir("testdata/needs")
	for _, tc := range []struct {
		golden string
		args   []string
	}{
		{"needs.txt", []string{"needs", "./..."}},
		{"needs-all.txt", []string{"needs", "-all", "./..."}},
		{"needs-all.json", []string{"needs", "-all", "-json", "./..."}},
	} {
		t.Run(tc.golden, func(t *testing.T) {
			var out, errOut bytes.Buffer
			if code := run(tc.args, &out, &errOut); code != 0 {
				t.Fatalf("run(%q) = %d\n%s", tc.args, code, errOut.String())
			}
			path := filepath.Join(golden, tc.golden)
			if *update {
				if err := os.WriteFile(path, out.Bytes(), 0o644); err != nil {
					t.Fatal(err)
				}
				return
			}
			want, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			if out.String() != string(want) {
				t.Errorf("run(%q):\n%s\nwant:\n%s", tc.args, out.String(), want)
			}
		})
	}
}

// TestNeedsInside: needs looks inside a construct that go2lean rejects, such as
// a select, a goroutine and a deferred function literal. The golden file has
// the gaps inside each one.
func TestNeedsInside(t *testing.T) {
	golden, err := filepath.Abs(filepath.Join("testdata", "needsinside.txt"))
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir("testdata/needsinside")
	var out, errOut bytes.Buffer
	if code := run([]string{"needs", "./..."}, &out, &errOut); code != 0 {
		t.Fatalf("run = %d\n%s", code, errOut.String())
	}
	if *update {
		if err := os.WriteFile(golden, out.Bytes(), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(golden)
	if err != nil {
		t.Fatal(err)
	}
	if out.String() != string(want) {
		t.Errorf("the output is:\n%s\nwant:\n%s", out.String(), want)
	}
}

// TestNeedsBuildConstraints checks that go2lean needs reads only the files
// that go build uses. The package in testdata/tags has files for other
// platforms and build tags, with the same names and another package name. Read
// together, they give "redeclared" and "expected package" errors.
func TestNeedsBuildConstraints(t *testing.T) {
	t.Chdir("testdata/tags")
	var out, errOut bytes.Buffer
	if code := run([]string{"needs", "-all", "./..."}, &out, &errOut); code != 0 {
		t.Fatalf("run = %d\n%s\n%s", code, out.String(), errOut.String())
	}
	for _, bad := range []string{"redeclared", "expected package", "could not read"} {
		if strings.Contains(out.String(), bad) {
			t.Errorf("output has %q:\n%s", bad, out.String())
		}
	}
	if !strings.Contains(out.String(), "for loop") {
		t.Errorf("output has no result for a.go:\n%s", out.String())
	}
}

// TestNeedsDeterministic runs go2lean needs several times on a module whose
// package lib has methods of one name on several types, and a function of
// that name too, and checks that the output is the same each time (#101).
// The in-out parameters of the functions of another package of the program
// were kept by name, so the last method in the order of a Go map won.
func TestNeedsDeterministic(t *testing.T) {
	t.Chdir("testdata/samename")
	var first string
	for i := 0; i < 5; i++ {
		var out, errOut bytes.Buffer
		if code := run([]string{"needs", "-all", "./..."}, &out, &errOut); code != 0 {
			t.Fatalf("run = %d\n%s\n%s", code, out.String(), errOut.String())
		}
		if i == 0 {
			first = out.String()
			// Only the call of A.Fill writes its argument.
			if !strings.Contains(first, "at: app/app.go:8:15\n") || strings.Contains(first, "app.go:12") || strings.Contains(first, "app.go:16") {
				t.Fatalf("want one error, at app/app.go:8:15:\n%s", first)
			}
			continue
		}
		if out.String() != first {
			t.Fatalf("run %d:\n%s\nrun 1:\n%s", i+1, out.String(), first)
		}
	}
}

// TestNeedsListFails runs go2lean needs on a module where go list fails on
// two packages: one imports a package that does not exist, and one does not
// compile. go2lean needs reports the error of go list for each of them, goes
// on with the other package, and does not type-check the dependencies from
// source, which took more than an hour on a large module (#112).
func TestNeedsListFails(t *testing.T) {
	t.Chdir("testdata/listfail")
	var out, errOut bytes.Buffer
	if code := run([]string{"needs", "-json", "./..."}, &out, &errOut); code != 1 {
		t.Fatalf("run = %d, want 1\n%s\n%s", code, out.String(), errOut.String())
	}
	if errOut.Len() != 0 {
		t.Errorf("stderr:\n%s", errOut.String())
	}
	var rep needsReport
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatal(err)
	}
	if len(rep.Models) != 1 || rep.Models[0].Name != "os.Hostname" || rep.Models[0].Positions[0] != "good/good.go:9:15" {
		t.Errorf("models = %+v, want os.Hostname at good/good.go:9:15", rep.Models)
	}
	want := map[string]string{"./missing": "example.com/listfail/nothere", "./typeerr": "cannot use"}
	if len(rep.Packages) != len(want) {
		t.Fatalf("packages = %+v, want %d", rep.Packages, len(want))
	}
	for _, p := range rep.Packages {
		if !strings.HasPrefix(p.Error, "go list: ") || !strings.Contains(p.Error, want[p.Dir]) {
			t.Errorf("%s: error %q, want the error of go list with %q", p.Dir, p.Error, want[p.Dir])
		}
	}
}

// TestNewerGo checks that go2lean stops with a clear error, before it runs
// the go command, in a module that needs a newer Go than go2lean was built
// with (#112). The go command would switch to that Go, and go2lean could not
// read its export data.
func TestNewerGo(t *testing.T) {
	t.Chdir("testdata/newergo")
	for _, args := range [][]string{{"needs", "./..."}, {"gen", "./p"}, {"check", "./..."}} {
		var out, errOut bytes.Buffer
		if code := run(args, &out, &errOut); code != 1 {
			t.Fatalf("run(%q) = %d, want 1\n%s\n%s", args, code, out.String(), errOut.String())
		}
		for _, want := range []string{"needs go1.999.1", "toolchain go1.999.1", "built with " + runtime.Version(), "go install", "go tool go2lean"} {
			if !strings.Contains(errOut.String(), want) {
				t.Errorf("run(%q): stderr has no %q:\n%s", args, want, errOut.String())
			}
		}
	}
}

// TestNeedsSession checks that sharing the analysis of the dependencies
// between the packages of one run (issue #369) does not change the output:
// go2lean needs gives the same text and JSON with a session, as in the
// command, as it does with each package analysed on its own. The modules
// have packages that import each other, with and without contracts.
func TestNeedsSession(t *testing.T) {
	for _, mod := range []string{"needs", "multipkg", "samename", "needslib", "tags", "cascade"} {
		for _, all := range []bool{false, true} {
			for _, asJSON := range []bool{false, true} {
				name := fmt.Sprintf("%s/all=%v/json=%v", mod, all, asJSON)
				t.Run(name, func(t *testing.T) {
					t.Chdir(filepath.Join("testdata", mod))
					dirs, err := listPackageDirs([]string{"./..."}, all)
					if err != nil {
						t.Skip(err) // no package with contracts
					}
					var plain, shared bytes.Buffer
					okPlain := needs(dirs, translate.Options{All: all}, asJSON, &plain)
					okShared := needs(dirs, translate.Options{All: all, Session: translate.NewSession()}, asJSON, &shared)
					if okPlain != okShared || plain.String() != shared.String() {
						t.Errorf("with a session:\n%s\nwithout:\n%s", shared.String(), plain.String())
					}
				})
			}
		}
	}
}

// TestNeedsFunctions checks the share of functions of -all, and that the
// names that an unsupported statement leaves with no value are counted with
// it, not as blockers of their own (issues #360, #369). In testdata/cascade
// Count has one unsupported assertion, and four uses of the names it sets.
func TestNeedsFunctions(t *testing.T) {
	t.Chdir("testdata/cascade")
	var out, errOut bytes.Buffer
	if code := run([]string{"needs", "-all", "-json", "./..."}, &out, &errOut); code != 0 {
		t.Fatalf("run = %d\n%s", code, errOut.String())
	}
	var rep needsReport
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatal(err)
	}
	if len(rep.Unsupported) != 1 || rep.Unsupported[0].Count != 1 || rep.Unsupported[0].Cascade != 4 {
		t.Errorf("unsupported = %+v, want one construct at one place with 4 in the cascade", rep.Unsupported)
	}
	if len(rep.Functions) != 1 {
		t.Fatalf("functions = %+v", rep.Functions)
	}
	f := rep.Functions[0]
	if f.Total != 3 || f.Translate != 1 || f.Trusted != 1 || f.Blocked != 1 || len(f.BlockedFuncs) != 1 || f.BlockedFuncs[0].Name != "Count" {
		t.Errorf("functions = %+v, want 3: 1 translate, 1 trusted, 1 blocked (Count)", f)
	}
	// Without -all the share is not given: only the code that contracts
	// reach is translated.
	out.Reset()
	if code := run([]string{"needs", "-json", "./..."}, &out, &errOut); code == 0 && strings.Contains(out.String(), `"functions"`) {
		t.Errorf("needs without -all has functions:\n%s", out.String())
	}
}

// TestNeedsStatus checks that go2lean needs uses the registry of
// internal/libstatus/status.tsv (issue #558): the havoc and assumption models
// that the translated code reaches are listed, and a library call with no model
// shows its status, with a helper that has no dispatch yet apart from the
// supported calls. Run with -update to write testdata/needs-status.txt.
func TestNeedsStatus(t *testing.T) {
	golden, err := filepath.Abs("testdata")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir("testdata/needsstatus")
	defer func(r []byte) { statusRegistry = r }(statusRegistry)
	statusRegistry = []byte("os.Getwd\thavoc\thavoc\tOs.lean:osGetwd\tExternal input or effect\n" +
		"time.Now\thavoc\thavoc\tSys.lean:timeNow\tExternal clock\n" +
		"bytes.Buffer\tmodelled\tassumption\tState.lean:Buffer\tNo observable capacity\n" +
		"bytes.Buffer.WriteString\tmodelled\tassumption\tState.lean:bufferWriteString\tUnder the size limit\n" +
		"os.Getppid\tnot yet\tunreviewed\tOs.lean:osGetppid\tLibrary helper only, dispatch pending\n" +
		"os.Getpagesize\trejected\trejected\t\tNo stable value\n")
	var out, errOut bytes.Buffer
	if code := run([]string{"needs", "."}, &out, &errOut); code != 0 {
		t.Fatalf("needs = %d\n%s", code, errOut.String())
	}
	path := filepath.Join(golden, "needs-status.txt")
	if *update {
		if err := os.WriteFile(path, out.Bytes(), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if out.String() != string(want) {
		t.Errorf("needs:\n%s\nwant:\n%s", out.String(), want)
	}
	// The JSON has the same: the fidelity of each reached model and the status
	// of each call with no model.
	out.Reset()
	if code := run([]string{"needs", "-json", "."}, &out, &errOut); code != 0 {
		t.Fatalf("needs -json = %d\n%s", code, errOut.String())
	}
	var rep needsReport
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatal(err)
	}
	fidelity := map[string]string{}
	for _, r := range rep.Reached {
		fidelity[r.Name] = r.Fidelity
	}
	for name, f := range map[string]string{"time.Now": "havoc", "os.Getwd": "havoc", "bytes.Buffer.WriteString": "assumption"} {
		if fidelity[name] != f {
			t.Errorf("reached[%s] = %q, want %q", name, fidelity[name], f)
		}
	}
	for _, r := range rep.Reached {
		if r.Fidelity != "havoc" && r.Fidelity != "assumption" {
			t.Errorf("reached %s has fidelity %q", r.Name, r.Fidelity)
		}
	}
	status := map[string]string{}
	for _, n := range rep.Models {
		status[n.Name] = n.Status
	}
	if status["os.Getppid"] != "not yet" || status["os.Getpagesize"] != "rejected" {
		t.Errorf("status of os.Getppid = %q, os.Getpagesize = %q; want not yet, rejected", status["os.Getppid"], status["os.Getpagesize"])
	}
}
