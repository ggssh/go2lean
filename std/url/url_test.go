package url

import (
	"math/rand"
	"net/url"
	"os"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestSameAsStd checks every pair of bytes following a percent sign,
// including the invalid escapes and both cases of each hex digit.
func TestSameAsStd(t *testing.T) {
	for a := range 256 {
		for b := range 256 {
			x, y := byte(a), byte(b)
			s := string([]byte{'%', x, y})
			want, err := url.PathUnescape(s)
			valid := ishex(x) && ishex(y)
			if valid != (err == nil) {
				t.Fatalf("%q: accepted = %t, standard library error = %v", s, valid, err)
			}
			if valid {
				got := unhexByte(x)<<4 | unhexByte(y)
				if len(want) != 1 || got != want[0] {
					t.Fatalf("%q: decoded byte = %#x, standard library result = %q", s, got, want)
				}
			}
		}
	}
}

// TestEscapeString compares the translated algorithm with the public APIs
// on every byte and on strings crossing Go’s 64-byte scratch buffer boundary.
func TestEscapeString(t *testing.T) {
	inputs := []string{"", "a+b c/%", "é界", "\xff\x80\x00", strings.Repeat(" ", 65),
		strings.Repeat("/", 21), strings.Repeat("/", 21) + "a", strings.Repeat("/", 22)}
	for i := range 256 {
		inputs = append(inputs, string([]byte{byte(i)}))
	}
	rng := rand.New(rand.NewSource(188))
	for n := range 128 {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(rng.Intn(256))
		}
		inputs = append(inputs, string(b))
	}
	for _, tc := range []struct {
		name   string
		mode   encoding
		escape func(string) string
	}{
		{"QueryEscape", encodeQueryComponent, url.QueryEscape},
		{"PathEscape", encodePathSegment, url.PathEscape},
	} {
		for _, s := range inputs {
			got := escapeString(s, tc.mode)
			if want := tc.escape(s); got != want {
				t.Errorf("%s(%q): got %q, want %q", tc.name, s, got, want)
			}
		}
	}
}

// These helpers are private, so net/url has no entry in libPackages yet.
// TestStdUpToDate will cover this package once it exports a translated API.
func TestTranslationUpToDate(t *testing.T) {
	res, err := translate.Dir(".", translate.Options{Lib: true})
	if err != nil {
		t.Fatal(err)
	}
	gen, err := os.ReadFile("../../lean/Go2Lean/Gen/Url.lean")
	if err != nil {
		t.Fatal(err)
	}
	if res.Gen != string(gen) {
		t.Fatal("regenerate with go run ./cmd/go2lean gen -lib ./std/url")
	}
}
