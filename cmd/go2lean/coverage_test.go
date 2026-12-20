package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCoverageCommand(t *testing.T) {
	dir := t.TempDir()
	w := func(name, s string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	a := w("a.tsv", "Std.x\t4\t2\t2\t0\n")
	b := w("b.tsv", "Std.x\t1\t1\t0\t0\nStd.y\t3\t0\t3\t0\n")
	base := filepath.Join(dir, "base.tsv")
	var out, errb bytes.Buffer
	if code := coverageCmd([]string{"-write", base, a, b}, &out, &errb); code != 0 {
		t.Fatalf("write: %d %s %s", code, out.String(), errb.String())
	}
	got, _ := os.ReadFile(base)
	if !strings.Contains(string(got), "Std.x\t5\t3\t2\t0\n") || !strings.Contains(string(got), "Std.y\t3\t0\t3\t0\n") {
		t.Errorf("sum:\n%s", got)
	}
	out.Reset()
	if code := coverageCmd([]string{"-baseline", base, a, b}, &out, &errb); code != 0 {
		t.Errorf("same: %d %s", code, out.String())
	}
	// Std.x was exact in 3 calls; a run where its unknown results grew loses one.
	out.Reset()
	c := w("c.tsv", "Std.x\t5\t2\t3\t0\nStd.y\t3\t0\t3\t0\n")
	if code := coverageCmd([]string{"-baseline", base, c}, &out, &errb); code != 1 || !strings.Contains(out.String(), "coverage lost: Std.x: compared calls 3 -> 2") {
		t.Errorf("lost: %d %s", code, out.String())
	}
	out.Reset()
	if code := coverageCmd(nil, &out, &errb); code != 2 {
		t.Errorf("no file: %d", code)
	}
}
