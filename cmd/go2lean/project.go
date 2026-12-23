package main

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime/debug"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

func mustGetwd() string {
	wd, _ := os.Getwd()
	return wd
}

// packageDirs gives the package directories of the arguments. A directory
// is used as it is. A pattern with "..." (such as ./...) is expanded with
// `go list`, and only the packages that have a //lean: comment are kept,
// because go2lean translates only the packages that you verify.
func packageDirs(args []string) ([]string, error) {
	return listPackageDirs(args, false)
}

// listPackageDirs is packageDirs. If all is true, it keeps the packages that
// have no //lean: comment too.
func listPackageDirs(args []string, all bool) ([]string, error) {
	var out []string
	for _, a := range args {
		if !strings.Contains(a, "...") {
			out = append(out, a)
			continue
		}
		// go list fails for -race in GOFLAGS, and does not say why.
		if err := translate.CheckBuild("."); err != nil {
			return nil, err
		}
		var stderr bytes.Buffer
		// A directory with only test files is not a package to translate.
		cmd := exec.Command("go", "list", "-e", "-json=false", "-f", `{{if .GoFiles}}{{.Dir}}{{range .GoFiles}}{{"\t"}}{{.}}{{end}}{{end}}`, a)
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0") // as translate.GoFiles does
		cmd.Stderr = &stderr
		b, err := cmd.Output()
		if err != nil {
			return nil, fmt.Errorf("go list %s: %v\n%s", a, err, stderr.String())
		}
		wd := mustGetwd()
		for _, line := range strings.Split(strings.TrimSpace(string(b)), "\n") {
			if line == "" {
				continue
			}
			names := strings.Split(line, "\t")
			dir := names[0]
			ok, err := hasDirectives(dir, names[1:])
			if err != nil {
				return nil, err
			}
			if !ok && !all {
				continue
			}
			if rel, err := filepath.Rel(wd, dir); err == nil && !strings.HasPrefix(rel, "..") {
				dir = "./" + filepath.ToSlash(rel)
			}
			out = append(out, dir)
		}
	}
	if len(out) == 0 && all {
		return nil, errors.New("no packages")
	}
	if len(out) == 0 {
		return nil, errors.New("no packages with //lean: comments")
	}
	return out, nil
}

// hasDirectives tells if one of the Go files names of the package in dir has
// a //lean: comment.
func hasDirectives(dir string, names []string) (bool, error) {
	for _, n := range names {
		b, err := os.ReadFile(filepath.Join(dir, n))
		if err != nil {
			return false, err
		}
		if bytes.Contains(b, []byte("//lean:")) {
			return true, nil
		}
	}
	return false, nil
}

// buildVersion gives the version of this binary: the version that the
// release build sets, or else the module version that `go install` and
// `go get -tool` record (such as v0.1.1), or else "dev".
func buildVersion() string {
	if version != "dev" {
		return version
	}
	if bi, ok := debug.ReadBuildInfo(); ok && strings.HasPrefix(bi.Main.Version, "v") {
		return bi.Main.Version
	}
	return "dev"
}

// checkGoVersion checks that go2lean can read the export data of the Go
// that the modules of the current directory and of the directories in args
// need. An argument can be a directory or a pattern such as ./...; the
// others (flags, import paths) are skipped.
func checkGoVersion(args []string) error {
	dirs := []string{"."}
	for _, a := range args {
		d := strings.TrimSuffix(strings.TrimSuffix(a, "..."), "/")
		if d == "" || strings.HasPrefix(d, "-") {
			continue
		}
		if fi, err := os.Stat(d); err == nil && fi.IsDir() {
			dirs = append(dirs, d)
		}
	}
	for _, d := range dirs {
		if err := translate.CheckGoVersion(d); err != nil {
			return err
		}
	}
	return nil
}
