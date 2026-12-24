package translate

import (
	"strings"
	"testing"
)

// TestMadeErrors checks which code makes an error with memory in it
// (makesErrors). The rows declare the type. In a program that does so the
// answer has no effect (TestDeclaresMemError), but the code treats a type of the
// standard library in the same way.
func TestMadeErrors(t *testing.T) {
	const my = "type my []int\nfunc (my) Error() string { return \"\" }\n"
	const st = "type E struct{ s []int; n int; e error }\nfunc (*E) Error() string { return \"\" }\n"
	const inner = "type B struct{ s []int }\nfunc (x *B) set(m []int) { x.s = m }\ntype E struct{ B; f B }\nfunc (*E) Error() string { return \"\" }\n"
	for _, tc := range []struct {
		code string
		made bool
	}{
		// No value has memory.
		{my, false},
		{st, false},
		{my + "func f(e error) int { var m my; if errors.As(e, &m) { return m[0] }; return len(m) }", false},
		{my + "func f(e error) int { m, ok := e.(my); if ok { return m[0] }; switch m := e.(type) { case my: return m[0] }; m, _ = e.(my); return 0 }", false},
		{my + "func f(e, g error) int { m, ok := e.(my); m, ok = g.(my); var n, _ = e.(my); var s, _ = any(e).([]int); _ = ok; return len(m) + len(n) + len(s) }", false},
		{my + "func f(e any) int { switch x := e.(type) { case []int: return x[0]; case my: return x[0]; case error, string: _ = x }; return 0 }", false},
		{st + "var Err = &E{n: 1}\nvar _ error = (*E)(nil)\nfunc f(n int) *E { e := &E{n: n, s: nil}; e.n++; p := &e.n; *p = 2; return e }", true},
		{st + "func f(e error) error { x := &E{e: e}; x.e = e; return x }", true},
		{st + "func f(n int) error { return &E{n: n, e: &E{}} }", true},
		{st + "func f(e *E) { e.s[0] = 1; for i := range e.s { e.s[i] = 1 } }", false},
		{st + "func f(e error) string { var x *E; if errors.As(e, &x) { return fmt.Sprint(x) }; return fmt.Sprint(e) }", false},
		{"type E struct{ n int }\nfunc (E) Error() string { return \"\" }\nfunc f(n int) error { return E{n} }", false},
		{st + "var _ error = (*E)(nil)\nfunc f(e *E) { e.n++; e.e = e; p := &e.n; *p = 2 }", false},
		{st + "func f(e error) any { var x E; var y any = x; if z, ok := e.(*E); ok { y = z }; return []any{y, e} }", false},
		{st + "func (e *E) g() int { return e.n }\nfunc f(e error) int { x, _ := e.(*E); return x.g() }", false},
		// These can put memory in one.
		{st + "func f() error { return &E{} }", true},
		{st + "func f() error { return new(E) }", true},
		{st + "func f() any { var x error = &E{}; return x }", true},
		{st + "func f() any { var x error = &E{}; return any(x) }", true},
		{st + "func f() any { var x error = &E{}; return x.(interface{ Error() string }) }", true},
		{st + "func f() any { var x error = &E{}; switch y := x.(type) { case interface{}: return y }; return nil }", true},
		{st + "type A struct{ x any }\nfunc f() A { return A{&E{}} }", true},
		{st + "type A struct{ x any }\nfunc f() (a A) { a.x = &E{}; return }", true},
		{st + "func f() map[string]any { return map[string]any{\"a\": &E{}} }", true},
		{st + "func f() (r any) { for _, y := range []any{&E{}} { r = y }; return }", true},
		{st + "func f() func() error { return func() error { return &E{} } }", true},
		{st + "func f() []error { return []error{&E{}} }", true},
		{st + "func f() *error { var x error = &E{}; return &x }", true},
		{st + "func g(e error, n int) (error, int) { return e, n }\nfunc h(x any, n int) {}\nfunc f() { h(g(&E{}, 1)) }", true},
		{st + "func g(e error, n int) (any, int) { return e, n }\nfunc h(x any, n int) {}\nfunc f() { h(g(&E{}, 1)) }", true},
		{st + "func f(b []byte) error { var y any = &E{}; json.Unmarshal(b, y); return y.(error) }", true},
		{st + "func f(c chan any) { c <- &E{} }", true},
		{st + "func f() []any { return []any{&E{}} }", true},
		{st + "func f() func() any { return func() any { return &E{} } }", true},
		{st + "func f() any { var e E; return &e }", true},
		{st + "func (e *E) g() any { return e }\nfunc f() any { var e E; return e.g() }", true},
		{st + "func (e *E) g() any { return e }\nfunc f() func() any { var e E; return e.g }", true},
		{st + "func g[T any](x T) any { return &x }\nfunc f() any { var e E; return g(e) }", true},
		{"type E [1][]int\nfunc (E) Error() string { return \"\" }\nfunc f(s []int) error { var e E; x := e[:]; x[0] = s; return e }", true},
		{"type E struct{ a [1][]int }\nfunc (E) Error() string { return \"\" }\nfunc f(s []int) error { var e E; x := e.a[:]; x[0] = s; return e }", true},
		{st + "type A struct{ b []byte }\nfunc (A) Error() string { return \"\" }\nfunc (a A) As(x any) bool { return json.Unmarshal(a.b, x) == nil }", true},
		{my + "func f(s []int) error { return my(s) }", true},
		{my + "func f(s []int) error { var e my; e = s; return e }", true},
		{my + "func f(s []int) error { var e my = s; return e }", true},
		{my + "func f(s []int) my { return s }", true},
		{my + "func f(e my) error { return e }", true},
		{my + "func (e my) f(s []int) error { e = s; return e }", true},
		{my + "func g(s []int) ([]int, int) { return s, 1 }\nfunc f(s []int) error { var e my; e, _ = g(s); return e }", true},
		{my + "func f(s any) error { var e my; e, _ = s.([]int); return e }", true},
		{my + "func f(s any) error { var e my; (e), _ = (s.([]int)); return e }", true},
		{my + "func f(s any) error { var e my; ok := false; if e, ok = s.([]int); ok { return e }; return nil }", true},
		{my + "func f(s any) error { var e my; for e, _ = s.([]int); len(e) > 9; {}; return e }", true},
		{my + "func f(s any) error { var e my; e, ok := s.([]int); _ = ok; return e }", true},
		{my + "func f(s any) error { var e my; switch e, _ = s.([]int); len(e) {}; return e }", true},
		{my + "func f(s any) error { var e my; func() { e, _ = s.([]int) }(); return e }", true},
		{my + "func f(s map[int][]int) error { var e my; e, _ = s[1]; return e }", true},
		{my + "func f(s chan []int) error { var e my; e, _ = <-s; return e }", true},
		{my + "func f(s chan []int) error { var e my; select { case e = <-s: }; return e }", true},
		{my + "func f(s chan []int) error { var e my; select { case e, _ = <-s: }; return e }", true},
		{st + "func f(s any) error { var e E; e, _ = s.(struct{ s []int; n int; e error }); return &e }", true},
		{st + "func g(e error) (*E, int) { x, _ := e.(*E); return x, 1 }\nfunc h(x any, n int) { json.Unmarshal(nil, x) }\nfunc f(e error) { h(g(e)) }", false},
		{my + "func f(s [][]int) error { var e my; for _, e = range s {}; return e }", true},
		{my + "func f(s []int) error { c := make(chan my, 1); c <- s; return <-c }", true},
		{my + "type b struct{ m my }", true},
		{my + "type a = my", true},
		{my + "func f(s []int) error { return *(*my)(&s) }", true},
		{my + "func f(s []int) error { var e my; p := (*[]int)(&e); *p = s; return e }", true},
		{my + "func g[T any](a, b T) T { return b }\nfunc f(s []int) error { var e my; return g(e, s) }", true},
		{my + "func g[T ~[]int](e T, s []int) T { return T(s) }\nfunc f(s []int) error { var e my; return g(e, s) }", true},
		{my + "func f(s []int) error { var e my; e = append(e, 1); return e }", true},
		{my + "func f(e error, b []byte) { if m, ok := e.(my); ok { json.Unmarshal(b, m) } }", false},
		{my + "func f(e error, b []byte) { json.Unmarshal(b, e) }", false},
		{st + "func f(s []int) error { return &E{s: s} }", true},
		{st + "func f(s []int) error { return &E{s, 1, nil} }", true},
		{st + "func f(s []int) error { e := &E{}; e.s = s; return e }", true},
		{st + "func f(s []int) error { e := &E{}; e.n, e.s = 1, s; return e }", true},
		{st + "func f(s [][]int) error { e := &E{}; for _, e.s = range s {}; return e }", true},
		{st + "func f(s []int) error { e := &E{}; p := &e.s; *p = s; return e }", true},
		{st + "func g(p *[]int, s []int) { *p = s }\nfunc f(s []int) error { e := &E{}; g(&e.s, s); return e }", true},
		{st + "func f(e *E, x struct{ s []int; n int; e error }) { *e = x }", true},
		{st + "func f(x struct{ s []int; n int; e error }) error { e := E{}; e = x; return &e }", true},
		{st + "func f(e *E, s []int) { x := (*struct{ s []int; n int; e error })(e); x.s = s }", false},
		{inner + "func f(s []int) error { e := &E{}; e.f.set(s); return e }", true},
		{inner + "func f(s []int) error { e := &E{}; e.set(s); return e }", true},
		{inner + "func f(s []int) error { e := &E{}; g := e.B.set; g(s); return e }", true},
		{"type E[T any] struct{ s T }\nfunc (E[T]) Error() string { return \"\" }\nfunc f(s []int) error { return E[[]int]{s} }", true},
		{"type E struct{ x any }\nfunc (E) Error() string { return \"\" }\nfunc f(s []int) error { return E{s} }", true},
		{"type E struct{ w io.Writer }\nfunc (E) Error() string { return \"\" }\nfunc f(w io.Writer) error { return E{w} }", true},
		{"type E func() int\nfunc (E) Error() string { return \"\" }\nfunc f(s []int) error { return E(func() int { return s[0] }) }", true},
	} {
		src := "package p\n\n"
		for _, p := range []string{"encoding/json", "errors", "fmt", "io", "reflect", "unsafe"} {
			if strings.Contains(tc.code, p[strings.LastIndex(p, "/")+1:]+".") {
				src += "import \"" + p + "\"\n"
			}
		}
		src += "\n" + tc.code + "\n"
		tr, err := check(map[string][]byte{"p.go": []byte(src)}, Options{})
		if err != nil {
			t.Errorf("%s: %v", tc.code, err)
			continue
		}
		if made := tr.makesErrors(); made != tc.made {
			t.Errorf("%s: makesErrors = %v, want %v", tc.code, made, tc.made)
		}
	}
}

// TestDeclaresMemError checks which programs declare an error type with memory
// in it, or make one of the standard library, so that a trusted function that writes a parameter cannot return an
// error (issue #912).
func TestDeclaresMemError(t *testing.T) {
	const m = "func (E) Error() string { return \"\" }\n"
	for _, tc := range []struct {
		code string
		want bool
	}{
		{"", false},
		{"type S struct{ s []int }", false},
		{"type E struct{ n int }\n" + m, false},
		{"type E struct{ e error; s string }\n" + m, false},
		{"type E interface{ error; F() []int }", false},
		{"type E []int\n" + m, true},
		{"type E struct{ s []int }\n" + m, true},
		{"type E struct{ p *int }\nfunc (*E) Error() string { return \"\" }", true},
		{"type E struct{ x any }\n" + m, true},
		{"type E struct{ f func() }\n" + m, true},
		{"type E[T any] struct{ x T }\nfunc (E[T]) Error() string { return \"\" }", true},
		{"type S struct{ error; s []int }", true},
		{"func f() { type S struct{ error; s []int } }", true},
		{"func f(s []int) error { return struct{ error; s []int }{nil, s} }", true},
		{"type A = struct{ error; s []int }", true},
		// The types of the standard library count if the program makes one.
		{"import \"os/exec\"\nfunc f(b []byte) error { return &exec.ExitError{Stderr: b} }", true},
		{"import (\"errors\"; \"os/exec\")\nfunc f(e error, b []byte) error { var x *exec.ExitError; if errors.As(e, &x) { x.Stderr = b }; return x }", true},
		{"import (\"errors\"; \"os/exec\")\nfunc f(e error) bool { var x *exec.ExitError; return errors.As(e, &x) }", false},
	} {
		tr, err := check(map[string][]byte{"p.go": []byte("package p\n\n" + tc.code + "\n")}, Options{})
		if err != nil {
			t.Fatalf("%s: %v", tc.code, err)
		}
		if got := tr.errorsMade(); got != tc.want {
			t.Errorf("%s: errorsMade = %v, want %v", tc.code, got, tc.want)
		}
	}
}
