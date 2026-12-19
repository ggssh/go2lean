package textbytes

import "testing"

func TestScanLine(t *testing.T) {
	for _, tc := range []struct {
		data  string
		eof   bool
		n     int
		token string
	}{
		{"", true, 0, ""},
		{"abc", false, 0, ""},
		{"abc", true, 3, "abc"},
		{"a\r\nb", false, 3, "a"},
		{"a\r\r", true, 3, "a\r"},
		{"\n", false, 1, ""},
		{"\r\n", true, 2, ""},
		{"é\xff\n", true, 4, "é\xff"},
	} {
		n, token, ok := ScanLine([]byte(tc.data), tc.eof)
		if !ok || n != tc.n || token != tc.token {
			t.Errorf("ScanLine(%q, %v) = %d, %q, %v, want %d, %q, true", tc.data, tc.eof, n, token, ok, tc.n, tc.token)
		}
	}
}

func TestScanByte(t *testing.T) {
	for _, eof := range []bool{false, true} {
		for _, data := range []string{"", "a", "é", "\xffb"} {
			want := data
			if len(want) > 1 {
				want = want[:1]
			}
			n, token, ok := ScanByte([]byte(data), eof)
			if !ok || n != len(want) || token != want {
				t.Errorf("ScanByte(%q, %v) = %d, %q, %v, want %d, %q, true", data, eof, n, token, ok, len(want), want)
			}
		}
	}
}

func TestScanRune(t *testing.T) {
	for _, tc := range []struct {
		data  string
		eof   bool
		n     int
		token string
	}{
		{"", true, 0, ""},
		{"ab", false, 1, "a"},
		{"éx", false, 2, "é"},
		{"�", true, 3, "�"},
		{"😀!", false, 4, "😀"},
		{"\xc2", false, 0, ""},
		{"\xc2", true, 1, "�"},
		{"\xe0\xa0", false, 0, ""},
		{"\xe0\x9f", false, 1, "�"},
		{"\xed\xa0", false, 1, "�"},
		{"\xf0\x8f", false, 1, "�"},
		{"\xf4\x90", false, 1, "�"},
		{"\xf4\x8f\xbf", false, 0, ""},
		{"\xf4\x8f\xbf", true, 1, "�"},
		{"\xf0\x90x", false, 1, "�"},
		{"\xff", false, 1, "�"},
	} {
		n, token, ok := ScanRune([]byte(tc.data), tc.eof)
		if !ok || n != tc.n || token != tc.token {
			t.Errorf("ScanRune(%q, %v) = %d, %q, %v, want %d, %q, true", tc.data, tc.eof, n, token, ok, tc.n, tc.token)
		}
	}
}
