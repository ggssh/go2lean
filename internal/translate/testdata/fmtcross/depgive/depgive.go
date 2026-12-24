// Package depgive has functions that give a value of another package to the
// library, which calls its methods (issue #912).
package depgive

import (
	"bytes"
	"encoding/json"
	"io"
)

func Any(x any) error { _, e := json.Marshal(x); return e }

func Two(x any) error { return Any(x) }

func Gen[T any](x T) error { _, e := json.Marshal(x); return e }

func Iface(x json.Marshaler) error { _, e := json.Marshal(x); return e }

func Many(x ...any) error { _, e := json.Marshal(x); return e }

type S struct{ X any }

func (s S) Do() error { _, e := json.Marshal(s.X); return e }

func Struct(x any) error { _, e := json.Marshal(S{x}); return e }

func Method(x any) error { return S{x}.Do() }

func Write(w io.Writer, s []byte) error { _, e := w.Write(s); return e }

func Copy(w io.Writer, s []byte) error { _, e := io.Copy(w, bytes.NewReader(s)); return e }

func Only(w io.Writer, s []byte) { w.Write(s) }
