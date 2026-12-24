package osfiles

import (
	"bytes"
	"flag"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestFiles(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "a.txt")
	if err := os.WriteFile(src, []byte("one\ntwo\nthree\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if !Exists(src) || Exists(filepath.Join(dir, "none")) {
		t.Error("Exists")
	}
	if Kind(src) != 0 || Kind(dir) != 1 || Kind(filepath.Join(dir, "none")) != -1 {
		t.Error("Kind")
	}
	if got := SizeOf(src, -7); got != 14 {
		t.Errorf("SizeOf = %d", got)
	}
	if got := SizeOf(filepath.Join(dir, "none"), -7); got != -7 {
		t.Errorf("SizeOf of a missing file = %d", got)
	}
	if got := Lines(src); got != 3 {
		t.Errorf("Lines = %d", got)
	}
	if got := Lines(filepath.Join(dir, "none")); got != -1 {
		t.Errorf("Lines of a missing file = %d", got)
	}
	if !Opens(src) || Opens(filepath.Join(dir, "none")) {
		t.Error("Opens")
	}
}

func TestCopySave(t *testing.T) {
	dir := t.TempDir()
	var w bytes.Buffer
	src := filepath.Join(dir, "src")
	dst := filepath.Join(dir, "dst")
	if err := Save(&w, filepath.Join(dir, "sub", "deep"), "src", []byte("hello")); err != nil {
		t.Fatal(err)
	}
	if err := Copy(&w, dst, filepath.Join(dir, "sub", "deep", "src")); err != nil {
		t.Fatal(err)
	}
	got, err := os.ReadFile(dst)
	if err != nil || string(got) != "hello" {
		t.Errorf("copy = %q, %v", got, err)
	}
	if err := Copy(&w, dst, src); err == nil {
		t.Error("Copy of a missing file")
	}
	wd, err := Tidy(&w, dst)
	if err != nil || wd == "" {
		t.Errorf("Tidy = %q, %v", wd, err)
	}
	if _, err := Tidy(&w, dst); err == nil {
		t.Error("Tidy of a removed file")
	}
	if !strings.Contains(w.String(), "copied") || !strings.Contains(w.String(), "removed") {
		t.Errorf("output = %q", w.String())
	}
}

func TestRead(t *testing.T) {
	if got := ReadLen(strings.NewReader("abcd")); got != 4 {
		t.Errorf("ReadLen = %d", got)
	}
	f, err := os.Open("osfiles.go")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	buf := make([]byte, 7)
	if n := Fill(f, buf); n != 7 || string(buf[:7]) != "// Pack" {
		t.Errorf("Fill = %d %q", n, buf)
	}
}

func TestEnv(t *testing.T) {
	t.Setenv("OSFILES_X", "x")
	if got := EnvOr("OSFILES_X", "d"); got != "x" {
		t.Errorf("EnvOr = %q", got)
	}
	if got := EnvOr("OSFILES_NONE", "d"); got != "d" {
		t.Errorf("EnvOr of a missing variable = %q", got)
	}
	var w bytes.Buffer
	t.Setenv("OSFILES_NAME", "x")
	if err := Export(&w, "y"); err != nil {
		t.Fatal(err)
	}
	if got := EnvOr("OSFILES_NAME", "d"); got != "y" {
		t.Errorf("EnvOr after Export = %q", got)
	}
	if got := Args(&w); got < 1 {
		t.Errorf("Args = %d", got)
	}
}

func TestFlags(t *testing.T) {
	if got := FirstArg("none"); got != "none" {
		t.Errorf("FirstArg = %q", got)
	}
	// Configure defines the flags in the default set, so it runs once.
	old := flag.CommandLine
	flag.CommandLine = flag.NewFlagSet("test", flag.ContinueOnError)
	defer func() { flag.CommandLine = old }()
	var w bytes.Buffer
	name, count := Configure(&w)
	if name != "world" || count != 1 {
		t.Errorf("Configure = %q, %d", name, count)
	}
}

func TestLogger(t *testing.T) {
	var w bytes.Buffer
	l := NewLogger(&w, "p")
	Warn(l, "careful")
	if !strings.Contains(w.String(), "p: ") || !strings.Contains(w.String(), "warning: careful") {
		t.Errorf("log = %q", w.String())
	}
	if got := Positive(l, 3); got != 3 {
		t.Errorf("Positive = %d", got)
	}
	if got := Nonzero(l, 4); got != 4 {
		t.Errorf("Nonzero = %d", got)
	}
	for name, f := range map[string]func(){
		"Positive": func() { Positive(l, 0) },
		"Nonzero":  func() { Nonzero(l, -1) },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("%s did not panic", name)
				}
			}()
			f()
		}()
	}
}

func TestCache(t *testing.T) {
	c := &Cache{n: 5}
	c.WarmTwice()
	if c.n != 5 {
		t.Errorf("n = %d", c.n)
	}
}
