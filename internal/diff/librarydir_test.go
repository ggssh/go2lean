package diff

import (
	"os"
	"path/filepath"
	"testing"
)

// A module outside the repository requires go2lean by path: its placeholders
// are read from that library.
func TestLibraryDir(t *testing.T) {
	lib := filepath.Join(t.TempDir(), "lean")
	if err := os.MkdirAll(filepath.Join(lib, "Go2Lean"), 0o755); err != nil {
		t.Fatal(err)
	}
	mod := t.TempDir()
	toml := "name = \"m\"\n\n[[require]]\nname = \"go2lean\"\npath = \"" + lib + "\"\n"
	if err := os.WriteFile(filepath.Join(mod, "lakefile.toml"), []byte(toml), 0o644); err != nil {
		t.Fatal(err)
	}
	if got := libraryDir(mod); got != lib {
		t.Errorf("libraryDir(module) = %q, want %q", got, lib)
	}
	if got := libraryDir(lib); got != lib {
		t.Errorf("libraryDir(library) = %q, want %q", got, lib)
	}
	if got := libraryDir(t.TempDir()); got == lib {
		t.Errorf("libraryDir(no lakefile) found %q", got)
	}
}
