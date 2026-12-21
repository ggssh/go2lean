package translate

import (
	"bufio"
	"encoding/hex"
	"flag"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// goSentinels are the values of stdSentinels in the Go of the test.
var goSentinels = map[string]error{
	"strconv.ErrSyntax":      strconv.ErrSyntax,
	"strconv.ErrRange":       strconv.ErrRange,
	"io.EOF":                 io.EOF,
	"io.ErrUnexpectedEOF":    io.ErrUnexpectedEOF,
	"io.ErrShortWrite":       io.ErrShortWrite,
	"io.ErrShortBuffer":      io.ErrShortBuffer,
	"io.ErrNoProgress":       io.ErrNoProgress,
	"io.ErrClosedPipe":       io.ErrClosedPipe,
	"io/fs.ErrInvalid":       fs.ErrInvalid,
	"io/fs.ErrPermission":    fs.ErrPermission,
	"io/fs.ErrExist":         fs.ErrExist,
	"io/fs.ErrNotExist":      fs.ErrNotExist,
	"io/fs.ErrClosed":        fs.ErrClosed,
	"os.ErrInvalid":          os.ErrInvalid,
	"os.ErrPermission":       os.ErrPermission,
	"os.ErrExist":            os.ErrExist,
	"os.ErrNotExist":         os.ErrNotExist,
	"os.ErrClosed":           os.ErrClosed,
	"encoding/hex.ErrLength": hex.ErrLength,
	"flag.ErrHelp":           flag.ErrHelp,
	"bufio.ErrTooLong":       bufio.ErrTooLong,
}

// TestStdSentinels checks the sentinels of the standard library against Go
// and against the Lean models: the same text, the same identity for
// os.ErrNotExist and fs.ErrNotExist (they are one variable), and a Lean
// definition with the identity and the text.
func TestStdSentinels(t *testing.T) {
	var lean strings.Builder
	for _, f := range []string{"Errors.lean", "Strings.lean", "Hex.lean", "Scanner.lean"} {
		b, err := os.ReadFile(filepath.Join("..", "..", "lean", "Go2Lean", f))
		if err != nil {
			t.Fatal(err)
		}
		lean.Write(b)
	}
	src := lean.String()
	if len(goSentinels) != len(stdSentinels) {
		t.Errorf("goSentinels has %d entries and stdSentinels %d", len(goSentinels), len(stdSentinels))
	}
	for key, ss := range stdSentinels {
		g, ok := goSentinels[key]
		if !ok {
			t.Errorf("%s: not in goSentinels", key)
			continue
		}
		// os.ErrNotExist and the like are the variables of io/fs.
		if strings.HasPrefix(key, "os.") {
			if g != goSentinels["io/fs."+strings.TrimPrefix(key, "os.")] {
				t.Errorf("%s is not the variable of io/fs, so it needs its own identity", key)
			}
			if ss.id != "io/fs."+strings.TrimPrefix(key, "os.") {
				t.Errorf("%s has the identity %s", key, ss.id)
			}
		} else if ss.id != key {
			t.Errorf("%s has the identity %s", key, ss.id)
		}
		re := regexp.MustCompile(`errorsSentinel "` + regexp.QuoteMeta(ss.id) + `"\s+\(GoString.ofString "([^"]*)"\)`)
		m := re.FindStringSubmatch(src)
		if m == nil {
			t.Errorf("%s: no Lean definition with the identity %q", key, ss.id)
			continue
		}
		if m[1] != g.Error() {
			t.Errorf("%s: Lean text %q, Go text %q", key, m[1], g.Error())
		}
		name := ss.lean[strings.Index(ss.lean, ".")+1:]
		if !strings.Contains(src, "def "+name+" ") && !strings.Contains(src, "def "+name+"\n") {
			t.Errorf("%s: no Lean definition %s", key, ss.lean)
		}
	}
}

// TestNumErrorText checks the model of the text of a *strconv.NumError
// against Go: "strconv." + Func + ": parsing " + Quote(Num) + ": " + Err.
func TestNumErrorText(t *testing.T) {
	_, err := strconv.Atoi("x")
	ne, ok := err.(*strconv.NumError)
	if !ok {
		t.Fatalf("Atoi gives %T", err)
	}
	if ne.Func != "Atoi" || ne.Num != "x" || ne.Err != strconv.ErrSyntax {
		t.Errorf("fields: %q %q %v", ne.Func, ne.Num, ne.Err)
	}
	if want := "strconv." + ne.Func + ": parsing " + strconv.Quote(ne.Num) + ": " + ne.Err.Error(); ne.Error() != want {
		t.Errorf("Error() = %q, want %q", ne.Error(), want)
	}
	if ne.Unwrap() != ne.Err {
		t.Error("Unwrap is not the field Err")
	}
}
