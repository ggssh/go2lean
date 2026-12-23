package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// TestPackageDirsCgo checks that a pattern finds a package whose //lean:
// comments are only in a file for cgo off, also with cgo on: gen then gives the
// error, and does not leave the package out (issue #858).
func TestPackageDirsCgo(t *testing.T) {
	dir := filepath.Join(t.TempDir(), "with space")
	for f, s := range map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"a/on.go":  "//go:build cgo\n\npackage p\n",
		"a/off.go": "//go:build !cgo\n\npackage p\n\n//lean:ensures true\nfunc F() {}\n",
	} {
		f = filepath.Join(dir, f)
		if err := os.MkdirAll(filepath.Dir(f), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(f, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("CGO_ENABLED", "1")
	t.Chdir(dir)
	got, err := packageDirs([]string{"./..."})
	if err != nil {
		t.Fatal(err)
	}
	if want := []string{"./a"}; !slices.Equal(got, want) {
		t.Errorf("packageDirs = %q, want %q", got, want)
	}
}

// TestPackageDirsFlags checks a pattern with GOFLAGS: go list takes -json from
// it too, and the error for -race is the one of go2lean, not of go list.
func TestPackageDirsFlags(t *testing.T) {
	dir := t.TempDir()
	for f, s := range map[string]string{"go.mod": "module m\n\ngo 1.24\n", "p.go": "package p\n\n//lean:ensures true\nfunc F() {}\n"} {
		if err := os.WriteFile(filepath.Join(dir, f), []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Chdir(dir)
	t.Setenv("GOFLAGS", "-json")
	if got, err := packageDirs([]string{"./..."}); err != nil || !slices.Equal(got, []string{"./."}) {
		t.Errorf("packageDirs = %q, %v", got, err)
	}
	t.Setenv("GOFLAGS", "-race")
	if _, err := packageDirs([]string{"./..."}); err == nil || !strings.Contains(err.Error(), "GOFLAGS has -race: go2lean reads") {
		t.Errorf("error = %v, want the reason for -race", err)
	}
}
