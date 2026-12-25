// Package trustedhiddenmore has more //lean:trusted functions that read whether an
// empty slice is nil (issue #988): they run in GoIO. The ones after Zero do not
// read it, and run in GoM.
package trustedhiddenmore

import (
	"encoding/asn1"
	"encoding/json"
	"encoding/xml"
	"fmt"
	"go/ast"
	"go/token"
	htmltemplate "html/template"
	"log/slog"
	"strings"
	"unsafe"
)

type T struct {
	Xs []int
}

//lean:trusted
//lean:ensures true
func Switch(s []int) bool {
	switch s {
	case nil:
		return true
	}
	return false
}

//lean:trusted
//lean:ensures true
func ToArray(s []int) bool { return (*[0]int)(s) == nil }

//lean:trusted
//lean:ensures true
func Encoder(s []int) string {
	var sb strings.Builder
	var e interface{ Encode(any) error } = json.NewEncoder(&sb)
	_ = e.Encode(s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Data(s []int) bool { return unsafe.SliceData(s) == nil }

//lean:trusted
//lean:ensures true
func Ast(s []int) string {
	var sb strings.Builder
	_ = ast.Fprint(&sb, token.NewFileSet(), s, nil)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Log(s []int) string {
	var sb strings.Builder
	slog.New(slog.NewJSONHandler(&sb, nil)).Info("m", "s", s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Errorf(s []int) string { return fmt.Errorf("%#v", s).Error() }

//lean:trusted
//lean:ensures true
func Appendf(s []int) string { return string(fmt.Appendf(nil, "%#v", s)) }

//lean:trusted
//lean:ensures true
func Fprintf(s []int) string {
	var sb strings.Builder
	_, _ = fmt.Fprintf(&sb, "%#v", s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Printf(s []int) int { n, _ := fmt.Printf("%#v", s); return n }

//lean:trusted
//lean:ensures true
func Xml(t T) string { b, _ := xml.Marshal(t); return string(b) }

//lean:trusted
//lean:ensures true
func Asn1(s []int) string { b, _ := asn1.Marshal(s); return string(b) }

//lean:trusted
//lean:ensures true
func Html(s []int) string {
	var sb strings.Builder
	_ = htmltemplate.Must(htmltemplate.New("").Parse(`{{printf "%#v" .}}`)).Execute(&sb, s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Indent(s []int) string { b, _ := json.MarshalIndent(s, "", " "); return string(b) }

type encoder interface{ Encode(any) error }

// Value uses a method of an interface as a value.
//
//lean:trusted
//lean:ensures true
func Value(s []int) string {
	var sb strings.Builder
	var e encoder = json.NewEncoder(&sb)
	f := e.Encode
	_ = f(s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Expr(s []int) string {
	var sb strings.Builder
	_ = encoder.Encode(json.NewEncoder(&sb), s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func ExprType(s []int) string {
	var sb strings.Builder
	_ = (*json.Encoder).Encode(json.NewEncoder(&sb), s)
	return sb.String()
}

//lean:trusted
//lean:ensures true
func Raw(s []byte) string { b, _ := json.RawMessage(s).MarshalJSON(); return string(b) }

//lean:trusted
//lean:ensures true
func RawIface(s []byte) string {
	var m json.Marshaler = json.RawMessage(s)
	b, _ := m.MarshalJSON()
	return string(b)
}

//lean:trusted
//lean:ensures true
func RawExpr(s []byte) string {
	b, _ := json.RawMessage.MarshalJSON(json.RawMessage(s))
	return string(b)
}

//lean:trusted
//lean:ensures true
func StringPointer(s []byte) bool {
	return unsafe.StringData(unsafe.String(unsafe.SliceData(s), len(s))) == nil
}

//lean:trusted
//lean:ensures true
func WithParams(s []int) string { b, _ := asn1.MarshalWithParams(s, "set"); return string(b) }

//lean:trusted
//lean:ensures true
func AstPrint(s []int) bool { return ast.Print(token.NewFileSet(), s) == nil }

// Length panics for nil, and not for make([]byte, 0, 1).
//
//lean:trusted
//lean:ensures true
func Length(s []byte) (r int) {
	defer func() {
		if recover() != nil {
			r = 9
		}
	}()
	return len(unsafe.String(unsafe.SliceData(s), 1))
}

//lean:trusted
//lean:ensures true
func LengthSlice(s []byte) (r int) {
	defer func() {
		if recover() != nil {
			r = 9
		}
	}()
	return len(unsafe.Slice(unsafe.SliceData(s), 1))
}

//lean:trusted
//lean:ensures true
func OtherLength(s, t []byte) int { return len(unsafe.String(unsafe.SliceData(s), len(t))) }

func one(s []byte) int { return 1 }

//lean:trusted
//lean:ensures true
func FuncLength(s []byte) int { return len(unsafe.String(unsafe.SliceData(s), one(s))) }

func part(s []byte) []byte { return s }

//lean:trusted
//lean:ensures true
func CallLength(s []byte) int { return len(unsafe.String(unsafe.SliceData(part(s)), len(part(s)))) }

// Literals has the length of another slice.
//
//lean:trusted
//lean:ensures true
func Literals(s, t []byte) (r int) {
	defer func() {
		if recover() != nil {
			r = 9
		}
	}()
	return len(unsafe.String(unsafe.SliceData([][]byte{s}[0]), len([][]byte{t}[0])))
}

type bytesOf struct{ b []byte }

//lean:trusted
//lean:ensures true
func FieldLiterals(s, t []byte) int {
	return len(unsafe.String(unsafe.SliceData(bytesOf{s}.b), len(bytesOf{t}.b)))
}

// Field has the length of the same field.
//
//lean:trusted
//lean:ensures true
func Field(s []byte) string {
	var q bytesOf
	q.b = append(q.b, s...)
	return unsafe.String(unsafe.SliceData(q.b), len(q.b))
}

// Zero has a pointer that only makes the string.
//
//lean:trusted
//lean:ensures true
func Zero(b []byte) string { return unsafe.String(unsafe.SliceData(b), len(b)) }

// Known is not nil.
//
//lean:trusted
//lean:ensures true
func Known(n int) int {
	s := make([]int, n&7)
	switch s {
	case nil:
		return 0
	}
	if unsafe.SliceData(s) == nil || (*[0]int)(s) == nil {
		return 1
	}
	return 2
}

// ToOne panics for each empty slice.
//
//lean:trusted
//lean:ensures true
func ToOne(s []int) bool { return (*[1]int)(s) == nil }

// Tag is a switch over an integer.
//
//lean:trusted
//lean:ensures true
func Tag(s []int) int {
	switch len(s) {
	case 0:
		return 1
	}
	return 2
}

// EncodeInt has no slice for the encoder.
//
//lean:trusted
//lean:ensures true
func EncodeInt(n int) string {
	var sb strings.Builder
	var e interface{ Encode(int) error } = intEncoder{1}
	_ = e.Encode(n)
	return sb.String()
}

type intEncoder struct{ n int }

func (e intEncoder) Encode(n int) error { return nil }

// ExprInt has no slice for the encoder.
//
//lean:trusted
//lean:ensures true
func ExprInt(n int) string {
	var sb strings.Builder
	_ = (*json.Encoder).Encode(json.NewEncoder(&sb), struct{ N int }{n})
	return sb.String()
}

// Bytes makes a slice of the bytes of a string.
//
//lean:trusted
//lean:ensures true
func Bytes(s string) int { return len(unsafe.Slice(unsafe.StringData(s), len(s))) }
