// Package errs uses the error values that go2lean has models of
// (lean/Go2Lean/Errors.lean): sentinels, %w in fmt.Errorf, errors.Is,
// errors.As, errors.Join and errors.Unwrap, error types of the package (with
// value receivers and with pointer receivers), and the errors of the
// standard library (io.EOF, os.ErrNotExist, *strconv.NumError).
// The differential test runs these functions in Go and in Lean, so it
// compares the models with Go.
package errs

import (
	"errors"
	"fmt"
	"io"
	"os"
	"strconv"
)

// ErrNotFound is the error of a key that is not in the table.
var ErrNotFound = errors.New("not found")

// ErrEmpty is the error of an empty key.
var ErrEmpty = errors.New("empty key")

// KeyError is an error about a key, with a code. It wraps Err.
type KeyError struct {
	Key  string
	Code int
	Err  error
}

// Error gives the text of the error.
//
//lean:weak a contract cannot give the text of fmt.Sprintf("key %q: %v"): the example is a test of the models of errors with run-diff, which compares the text with Go
func (e KeyError) Error() string {
	return fmt.Sprintf("key %q: %v", e.Key, e.Err)
}

// Unwrap gives the error that e wraps.
//
//lean:ensures (result == nil) == (e.Err == nil)
func (e KeyError) Unwrap() error {
	return e.Err
}

// Find gives the value of key in a table with one key, "a".
//
//lean:ensures (err == nil) == (key == "a")
//lean:ensures err == nil ==> n == 1
//lean:ensures (key == "") == errors.Is(err, ErrEmpty)
//lean:ensures (key != "" && key != "a") == errors.Is(err, ErrNotFound)
//lean:ensures (key == "") == (err == ErrEmpty)
func Find(key string) (n int, err error) {
	if key == "" {
		return 0, ErrEmpty
	}
	if key != "a" {
		return 0, fmt.Errorf("find %q: %w", key, ErrNotFound)
	}
	return 1, nil
}

// Lookup is Find, with the error in a KeyError.
//
//lean:ensures (result1 == nil) == (key == "a")
//lean:ensures (key != "" && key != "a") == errors.Is(result1, ErrNotFound)
//lean:ensures (key == "") == errors.Is(result1, ErrEmpty)
func Lookup(key string, code int) (int, error) {
	n, err := Find(key)
	if err != nil {
		return 0, KeyError{Key: key, Code: code, Err: err}
	}
	return n, nil
}

// IsNotFound tells if err is ErrNotFound or wraps it.
//
//lean:ensures result == errors.Is(err, ErrNotFound)
func IsNotFound(err error) bool {
	return errors.Is(err, ErrNotFound)
}

// IsNil is errors.Is with a nil target.
//
//lean:ensures result == (err == nil)
func IsNil(err error) bool {
	return errors.Is(err, nil)
}

// CodeOf gives the code of the first KeyError in the chain of err, or -1 if
// there is none.
//
//lean:ensures err == nil ==> result == -1
func CodeOf(err error) int {
	var ke KeyError
	if errors.As(err, &ke) {
		return ke.Code
	}
	return -1
}

// LookupCode gives the code of the KeyError in the error of Lookup2.
//
//lean:ensures key == "a" ==> result == -1
//lean:ensures key != "a" ==> result == code
func LookupCode(key string, code int) int {
	var err error
	if key != "a" {
		err = fmt.Errorf("lookup: %w", KeyError{Key: key, Code: code, Err: ErrNotFound})
	}
	var ke KeyError
	if !errors.As(err, &ke) {
		return -1
	}
	return ke.Code
}

// HasKeyError is errors.As in an assignment.
//
//lean:ensures result == (key != "a")
func HasKeyError(key string, code int) bool {
	var err error
	if key != "a" {
		err = KeyError{Key: key, Code: code}
	}
	var ke KeyError
	ok := errors.As(err, &ke)
	return ok
}

// AsInReturn is errors.As in a return.
//
//lean:ensures result == (code != 0)
func AsInReturn(code int) bool {
	var err error
	if code != 0 {
		err = fmt.Errorf("code %d: %w", code, KeyError{Code: code})
	}
	var ke KeyError
	return errors.As(err, &ke)
}

// Both wraps two errors with two %w verbs: a nil error is not wrapped.
//
//lean:ensures result != nil
//lean:ensures errors.Is(result, ErrNotFound) == a
//lean:ensures errors.Is(result, ErrEmpty) == b
func Both(a, b bool) error {
	var e1, e2 error
	if a {
		e1 = ErrNotFound
	}
	if b {
		e2 = ErrEmpty
	}
	return fmt.Errorf("both: %w and %w", e1, e2)
}

// Joined is errors.Join of two errors that can be nil.
//
//lean:ensures (result == nil) == (!a && !b)
//lean:ensures errors.Is(result, ErrNotFound) == a
//lean:ensures errors.Is(result, ErrEmpty) == b
func Joined(a, b bool) error {
	var e1, e2 error
	if a {
		e1 = fmt.Errorf("a: %w", ErrNotFound)
	}
	if b {
		e2 = ErrEmpty
	}
	return errors.Join(e1, e2)
}

// UnwrapOnce is errors.Unwrap of an error with one %w.
//
//lean:ensures result
func UnwrapOnce(key string) bool {
	err := fmt.Errorf("key %q: %w", key, ErrNotFound)
	return errors.Unwrap(err) == ErrNotFound
}

// UnwrapJoin is errors.Unwrap of errors.Join: nil, because a joined error
// has an Unwrap() []error method.
//
//lean:ensures result
func UnwrapJoin() bool {
	return errors.Unwrap(errors.Join(ErrNotFound, ErrEmpty)) == nil
}

// NewIsNotSentinel shows that errors.New makes a new error: an error with
// the same text is not ErrNotFound.
//
//lean:ensures !result
func NewIsNotSentinel() bool {
	return errors.Is(errors.New("not found"), ErrNotFound)
}

// PlainErrorf is fmt.Errorf with %v: it does not wrap the error.
//
//lean:ensures !result
func PlainErrorf() bool {
	return errors.Is(fmt.Errorf("x: %v", ErrNotFound), ErrNotFound)
}

// IsSyntax tells if strconv.Atoi gives a syntax error for s.
//
//lean:ensures true
func IsSyntax(s string) bool {
	_, err := strconv.Atoi(s)
	return errors.Is(err, strconv.ErrSyntax)
}

// IsRange tells if strconv.ParseUint gives a range error for s.
//
//lean:ensures true
func IsRange(s string) bool {
	_, err := strconv.ParseUint(s, 10, 8)
	return errors.Is(err, strconv.ErrRange)
}

// Text gives the text of an error, or "" for nil.
//
//lean:ensures err == nil ==> result == ""
//lean:weak a contract cannot call err.Error(), so it says nothing of the text of an error that is not nil: the example is a test of the models of errors with run-diff
func Text(err error) string {
	if err == nil {
		return ""
	}
	return err.Error()
}

// KeyText gives the text of a KeyError.
//
//lean:weak a contract cannot give the text of fmt.Sprintf("key %q: %v"): the example is a test of the models of errors with run-diff, which compares the text with Go
func KeyText(key string, code int) string {
	return Text(KeyError{Key: key, Code: code, Err: ErrEmpty})
}

// CodeError is an error type with no Unwrap method. Its text is Msg, so the
// differential test compares the text with Go.
type CodeError struct {
	Code int
	Msg  string
}

// Error gives the message.
//
//lean:ensures result == e.Msg
func (e CodeError) Error() string {
	return e.Msg
}

// FirstCode is errors.As on errors.Join: the first CodeError, depth first.
//
//lean:ensures result == 3
func FirstCode(a, b string) int {
	err := errors.Join(fmt.Errorf("x: %w", CodeError{Code: 3, Msg: a}), CodeError{Code: 4, Msg: b})
	var ce CodeError
	if errors.As(err, &ce) {
		return ce.Code
	}
	return -1
}

// SecondCode is errors.As on two %w verbs, where the first is not a
// CodeError.
//
//lean:ensures result == 5
func SecondCode(a string) int {
	err := fmt.Errorf("%w, %w", ErrEmpty, CodeError{Code: 5, Msg: a})
	var ce CodeError
	if errors.As(err, &ce) {
		return ce.Code
	}
	return -1
}

// JoinText is errors.Join of two CodeErrors and nil: its text is the two
// texts with a new line between them.
//
//lean:ensures result != nil
func JoinText(a, b string) error {
	return errors.Join(CodeError{Code: 1, Msg: a}, nil, CodeError{Code: 2, Msg: b})
}

// NestedCode is errors.As through the Unwrap method of a KeyError.
//
//lean:ensures result == code
func NestedCode(code int) int {
	var err error = KeyError{Key: "k", Err: CodeError{Code: code, Msg: "m"}}
	var ce CodeError
	if errors.As(err, &ce) {
		return ce.Code
	}
	return -1
}

// MakeCodeError gives a CodeError, which fmt prints with its Error method.
//
//lean:ensures result.Code == code
func MakeCodeError(code int, msg string) CodeError {
	return CodeError{Code: code, Msg: msg}
}

// PtrError is an error type with pointer receivers, the usual form: a
// *PtrError is an error, a PtrError is not.
type PtrError struct {
	Code int
	Msg  string
	Err  error
}

// Error gives the message.
//
//lean:requires e != nil
//lean:ensures result == e.Msg
func (e *PtrError) Error() string {
	return e.Msg
}

// Unwrap gives the error that e wraps.
//
//lean:requires e != nil
//lean:ensures (result == nil) == (e.Err == nil)
func (e *PtrError) Unwrap() error {
	return e.Err
}

// NewPtrError gives a *PtrError, or nil for code 0.
//
//lean:ensures (result == nil) == (code == 0)
func NewPtrError(code int, msg string) error {
	if code == 0 {
		return nil
	}
	return &PtrError{Code: code, Msg: msg}
}

// PtrCode gives the code of the first *PtrError in the chain of err, or -1.
//
//lean:ensures err == nil ==> result == -1
func PtrCode(err error) int {
	var pe *PtrError
	if errors.As(err, &pe) {
		return pe.Code
	}
	return -1
}

// PtrWrapped is errors.As through %w to a *PtrError.
//
//lean:ensures result == code
func PtrWrapped(code int) int {
	err := fmt.Errorf("wrapped: %w", &PtrError{Code: code, Msg: "m"})
	var pe *PtrError
	if errors.As(err, &pe) {
		return pe.Code
	}
	return -1
}

// PtrNested is errors.As through the Unwrap method of a KeyError, to a
// *PtrError whose Unwrap method gives ErrNotFound.
//
//lean:ensures result == code
func PtrNested(code int) int {
	err := KeyError{Key: "k", Err: &PtrError{Code: code, Msg: "m", Err: ErrNotFound}}
	var pe *PtrError
	if errors.As(err, &pe) {
		return pe.Code
	}
	return -1
}

// PtrOuter is errors.As on a *PtrError that wraps a *PtrError: the first one
// in the walk is the outer one.
//
//lean:ensures result == 1
func PtrOuter(code int) int {
	var err error = &PtrError{Code: 1, Err: &PtrError{Code: code}}
	var pe *PtrError
	if errors.As(err, &pe) {
		return pe.Code
	}
	return -1
}

// PtrWrapsSentinel is errors.Is through the Unwrap method of a *PtrError.
//
//lean:ensures result
func PtrWrapsSentinel(msg string) bool {
	return errors.Is(&PtrError{Code: 1, Msg: msg, Err: ErrNotFound}, ErrNotFound)
}

// PtrIsNotValue shows that a *KeyError is not a KeyError: errors.As with a
// target KeyError does not find it.
//
//lean:ensures !result
func PtrIsNotValue(code int) bool {
	var err error = &KeyError{Code: code}
	var ke KeyError
	return errors.As(err, &ke)
}

// ValueIsNotPtr shows that a KeyError is not a *KeyError.
//
//lean:ensures !result
func ValueIsNotPtr(code int) bool {
	var err error = KeyError{Code: code}
	var ke *KeyError
	return errors.As(err, &ke)
}

// PtrKeyCode finds a *KeyError, an error type with value receivers.
//
//lean:ensures result == code
func PtrKeyCode(code int) int {
	var err error = &KeyError{Code: code}
	var ke *KeyError
	if errors.As(err, &ke) {
		return ke.Code
	}
	return -1
}

// PtrText gives the text of a *PtrError.
//
//lean:ensures result == msg
func PtrText(msg string) string {
	var err error = &PtrError{Msg: msg}
	return err.Error()
}

// PtrErrorf prints a *PtrError with %v: its text.
//
//lean:weak the model of fmt.Sprintf gives no text for a *PtrError that the contract can use: the example is a test of the models of errors with run-diff, which compares the text with Go
func PtrErrorf(msg string) string {
	return fmt.Sprintf("%v", &PtrError{Msg: msg})
}

// PtrJoined is errors.As on errors.Join of a *PtrError and a CodeError.
//
//lean:ensures result == 7
func PtrJoined(code int) int {
	err := errors.Join(CodeError{Code: code}, &PtrError{Code: 7})
	var pe *PtrError
	if errors.As(err, &pe) {
		return pe.Code
	}
	return -1
}

// IsEOF tells if err is io.EOF or wraps it.
//
//lean:ensures result == errors.Is(err, io.EOF)
func IsEOF(err error) bool {
	return errors.Is(err, io.EOF)
}

// IsEOFExact tells if err is io.EOF itself.
//
//lean:ensures result == (err == io.EOF)
func IsEOFExact(err error) bool {
	return err == io.EOF
}

// EOFWrapped shows that a wrapped io.EOF is io.EOF for errors.Is and not
// for ==.
//
//lean:ensures result
func EOFWrapped(s string) bool {
	err := fmt.Errorf("read %s: %w", s, io.EOF)
	return errors.Is(err, io.EOF) && err != io.EOF
}

// ReadErr gives an error as a reader does: io.EOF at the end, io.ErrUnexpectedEOF
// in the middle of a record, and nil else.
//
//lean:ensures n == 0 ==> result == io.EOF
//lean:ensures n == 1 ==> result == io.ErrUnexpectedEOF
//lean:ensures n > 1 ==> result == nil
func ReadErr(n int) error {
	switch n {
	case 0:
		return io.EOF
	case 1:
		return io.ErrUnexpectedEOF
	}
	return nil
}

// IsMissing tells if err is os.ErrNotExist or wraps it: os.ErrNotExist is
// fs.ErrNotExist, so the message of a missing file matches.
//
//lean:ensures result == errors.Is(err, os.ErrNotExist)
func IsMissing(err error) bool {
	return errors.Is(err, os.ErrNotExist)
}

// MissingWrapped wraps os.ErrNotExist.
//
//lean:ensures result
func MissingWrapped(name string) bool {
	err := fmt.Errorf("open %s: %w", name, os.ErrNotExist)
	return IsMissing(err) && !errors.Is(err, os.ErrExist) && !errors.Is(err, io.EOF)
}

// NumErrFunc gives the function name of the *strconv.NumError of Atoi(s).
//
//lean:weak the model of strconv.Atoi gives no error for a literal: a contract cannot say the Func of the error; the example is a test of the models with run-diff
func NumErrFunc(s string) string {
	_, err := strconv.Atoi(s)
	var ne *strconv.NumError
	if errors.As(err, &ne) {
		return ne.Func
	}
	return ""
}

// NumErrNum gives the input in the *strconv.NumError of Atoi(s).
//
//lean:weak the model of strconv.Atoi gives no error for a literal: a contract cannot say the Num of the error; the example is a test of the models with run-diff
func NumErrNum(s string) string {
	_, err := strconv.Atoi(s)
	var ne *strconv.NumError
	if errors.As(err, &ne) {
		return ne.Num
	}
	return ""
}

// NumErrIsSyntax tells if the *strconv.NumError of ParseUint(s, 10, 8) wraps
// ErrSyntax.
//
//lean:weak the model of strconv.ParseUint gives no error for a literal: a contract cannot say the Err of the error; the example is a test of the models with run-diff
func NumErrIsSyntax(s string) bool {
	_, err := strconv.ParseUint(s, 10, 8)
	var ne *strconv.NumError
	if errors.As(err, &ne) {
		return ne.Err == strconv.ErrSyntax
	}
	return false
}

// NumErrNone shows that errors.As does not find a *strconv.NumError in an
// error that is not one.
//
//lean:ensures !result
func NumErrNone() bool {
	var ne *strconv.NumError
	return errors.As(ErrEmpty, &ne)
}

// NumErrWrapped finds the *strconv.NumError in an error that wraps it.
//
//lean:ensures true
func NumErrWrapped(s string) bool {
	_, err := strconv.Atoi(s)
	var ne *strconv.NumError
	return errors.As(fmt.Errorf("parse: %w", err), &ne)
}

// Build gives an error of each kind that the models know, by n modulo 14, so
// that the differential test reaches each of them.
//
//lean:ensures n >= 0 && n % 14 == 0 ==> result == nil
//lean:ensures n >= 0 && n % 14 == 1 ==> result == io.EOF
//lean:ensures n >= 0 && n % 14 == 3 ==> result == os.ErrNotExist
//lean:ensures n >= 0 && n % 14 == 13 ==> result == ErrEmpty
//lean:ensures n >= 0 && n % 14 == 2 ==> errors.Is(result, io.EOF) && result != io.EOF
//lean:ensures n >= 0 && n % 14 == 4 ==> errors.Is(result, os.ErrNotExist) && result != os.ErrNotExist
//lean:ensures n >= 0 && (n % 14 == 5 || n % 14 == 6 || n % 14 == 7 || n % 14 == 10 || n % 14 == 11 || n % 14 == 12) ==> result != nil
func Build(n int, s string) error {
	switch uint(n) % 14 {
	case 0:
		return nil
	case 1:
		return io.EOF
	case 2:
		return fmt.Errorf("read %s: %w", s, io.EOF)
	case 3:
		return os.ErrNotExist
	case 4:
		return fmt.Errorf("open %s: %w", s, os.ErrNotExist)
	case 5:
		return &PtrError{Code: n, Msg: s}
	case 6:
		return fmt.Errorf("w: %w", &PtrError{Code: n, Msg: s, Err: io.ErrUnexpectedEOF})
	case 7:
		return KeyError{Key: s, Code: n, Err: &PtrError{Code: 70, Msg: s}}
	case 8:
		_, err := strconv.Atoi(s)
		return err
	case 9:
		_, err := strconv.ParseUint(s, 10, 8)
		return err
	case 10:
		return &KeyError{Key: s, Code: n}
	case 11:
		return errors.Join(io.EOF, &PtrError{Code: 11, Msg: s})
	case 12:
		return fmt.Errorf("a: %w, b: %w", os.ErrExist, &PtrError{Code: 12, Msg: s})
	}
	return ErrEmpty
}

// SentinelBits has a bit for each sentinel that errors.Is and == find in err.
//
//lean:ensures err == nil ==> kind == 0
//lean:weak the model of errors.Is does not say that an error that is one sentinel is not another, so a contract cannot give the bits of a sentinel: the example is a test of the models of errors with run-diff
func SentinelBits(err error) (kind int) {
	if errors.Is(err, io.EOF) {
		kind |= 1
	}
	if errors.Is(err, os.ErrNotExist) {
		kind |= 2
	}
	if errors.Is(err, io.ErrUnexpectedEOF) {
		kind |= 4
	}
	if errors.Is(err, os.ErrExist) {
		kind |= 8
	}
	if err == io.EOF {
		kind |= 16
	}
	return kind
}

// TypeBits has a bit for each error type that errors.As finds in err, the
// code of the first *PtrError, and the input of the first *strconv.NumError.
//
//lean:ensures true
func TypeBits(err error) (kind int, code int, num string) {
	var pe *PtrError
	if errors.As(err, &pe) {
		kind |= 1
		code = pe.Code
	}
	var ne *strconv.NumError
	if errors.As(err, &ne) {
		kind |= 2
		num = ne.Num
		if errors.Is(ne.Err, strconv.ErrRange) {
			kind |= 4
		}
	}
	return kind, code, num
}

// ValueBits has a bit for KeyError and a bit for *KeyError that errors.As
// finds in err.
//
//lean:ensures err == nil ==> kind == 0
//lean:weak a contract cannot say which error types errors.As finds in an error that is not nil: the example is a test of the models of errors with run-diff
func ValueBits(err error) (kind int) {
	var kv KeyError
	if errors.As(err, &kv) {
		kind |= 1
	}
	var kp *KeyError
	if errors.As(err, &kp) {
		kind |= 2
	}
	return kind
}

// Classify looks at the error of Build(n, s) with errors.Is and errors.As,
// and gives its text.
//
//lean:weak the results come from SentinelBits, ValueBits and TypeBits, whose contracts say little of an error that is not nil, and from err.Error(), whose text a contract cannot give: the example is a test of the models of errors with run-diff
func Classify(n int, s string) (sent int, types int, code int, num string, text string) {
	err := Build(n, s)
	sent = SentinelBits(err) + 1000*ValueBits(err)
	types, code, num = TypeBits(err)
	if err != nil {
		text = err.Error()
	}
	return sent, types, code, num, text
}
