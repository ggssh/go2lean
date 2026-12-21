package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const reflectedLocalSource = `package shortname

import "reflect"

type Local struct{}

func Path() string {
	return reflect.TypeOf((*Local)(nil)).Elem().PkgPath()
}
`

func TestReflectLocalPathRequiresGoPackage(t *testing.T) {
	for _, opts := range []Options{{}, {PkgPath: "example.org/unverified"}} {
		_, err := Sources(map[string][]byte{"input.go": []byte(reflectedLocalSource)}, opts)
		if err == nil || !strings.Contains(err.Error(), "without a verified runtime package path") {
			t.Fatalf("source-only translation should reject a local type with unknown path, got %v", err)
		}
	}
}

func TestReflectLocalPathIgnoresLayoutOverride(t *testing.T) {
	dir := t.TempDir()
	for file, src := range map[string]string{
		"go.mod":   "module example.org/actual\n\ngo 1.24\n",
		"input.go": reflectedLocalSource,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	res, err := Dir(dir, Options{PkgPath: "example.org/layout", ModulePath: "example.org/layout"})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(res.Gen, ".namedStruct "+stringLit("example.org/actual")) {
		t.Fatalf("generated descriptor did not use the Go package's import path:\n%s", res.Gen)
	}
}
