package urls

import "testing"

func TestUrls(t *testing.T) {
	raw := "HTTPS://user:pw@Example.com:8080/a%20b/c?q=1&r=2#frag"
	if !Valid(raw) || Valid("http://[::1") || Valid("%zz") {
		t.Error("Valid")
	}
	if Host(raw) != "Example.com" || Port(raw) != "8080" || Scheme(raw) != "https" {
		t.Errorf("Host %q Port %q Scheme %q", Host(raw), Port(raw), Scheme(raw))
	}
	if p, q, f := Fields(raw); p != "/a b/c" || q != "q=1&r=2" || f != "frag" {
		t.Errorf("Fields %q %q %q", p, q, f)
	}
	if got := Strip(raw); got != "https://user:pw@Example.com:8080/a%20b/c" {
		t.Errorf("Strip %q", got)
	}
	if UserName(raw) != "user" {
		t.Error("UserName")
	}
	if pw, ok := Secret(raw); pw != "pw" || !ok {
		t.Error("Secret")
	}
	if got := Hidden(raw); got != "https://user@Example.com:8080/a%20b/c?q=1&r=2#frag" {
		t.Errorf("Hidden %q", got)
	}
	if got := Build("http", "h", "/p q"); got != "http://h/p%20q" {
		t.Errorf("Build %q", got)
	}
	if QueryEscape("a b&c") != "a+b%26c" || PathEscape("a b/c") != "a%20b%2Fc" {
		t.Error("Escape")
	}
	if s, ok := Unescape("a+b%26"); s != "a b&" || !ok {
		t.Error("Unescape")
	}
	if _, ok := UnescapePath("%zz"); ok {
		t.Error("UnescapePath")
	}
	if !IsAbs(raw) || IsAbs("/x") || Path(raw) != "/a%20b/c" {
		t.Error("IsAbs or Path")
	}
	if Again("mailto:a@b.c") != "mailto:a@b.c" || WithUser("http://h/p", "n", "w") != "http://n:w@h/p" {
		t.Error("Again or WithUser")
	}
}

func TestResolve(t *testing.T) {
	if got := Resolve("http://h/a/b?q=1", "../c"); got != "http://h/c" {
		t.Errorf("Resolve %q", got)
	}
}
