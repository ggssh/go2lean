package translate

import (
	"strings"
	"testing"
)

// TestWeak: //lean:weak with a reason does not change the model (issue
// #186), and without a reason it is an error.
func TestWeak(t *testing.T) {
	const src = "package p\n\n// F halves.\n//\n%sfunc F(a int64) int64 {\n\treturn a / 2\n}\n"
	gen := func(line string) (string, error) {
		res, err := Sources(map[string][]byte{"p.go": []byte(strings.Replace(src, "%s", line, 1))}, Options{})
		if err != nil {
			return "", err
		}
		return res.Gen, nil
	}
	plain, err := gen("")
	if err != nil {
		t.Fatal(err)
	}
	weak, err := gen("//lean:weak only the absence of a panic matters\n")
	if err != nil {
		t.Fatal(err)
	}
	// The line of the function moves by one.
	if strings.ReplaceAll(weak, "p.go:6", "p.go:5") != plain {
		t.Errorf("//lean:weak changed the model:\n%s\nwant:\n%s", weak, plain)
	}
	if _, err := gen("//lean:weak\n"); err == nil || !strings.Contains(err.Error(), "//lean:weak needs a reason") {
		t.Errorf("//lean:weak with no reason: %v", err)
	}
}
