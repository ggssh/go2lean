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
